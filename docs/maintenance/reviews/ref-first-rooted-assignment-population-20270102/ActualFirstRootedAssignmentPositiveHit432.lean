import OriginalActualWholeMatchingAggregate851Port
import Mathlib.Tactic

/-! Distinguish one genuine original path hit in the positive
assignment population. Use the original matching auxiliary
cancellation before dropping validity. No signed total norm or
independent path expectation is used. Native source candidate. -/
namespace XuGap.MagneticGrid
noncomputable section
open scoped BigOperators
variable {S K:Type}[Fintype S][DecidableEq S][LT K]
variable {T:S→Type*}[∀s,Fintype (T s)]
variable (key:S↪K)(dec:∀s,T s→ActualChoice851 K)(w:∀s,T s→ℝ)
variable (u r:ℝ)(hu:0<u)(hr:0≤r)(hw:∀s t,0≤w s t)
variable (hrow:∀s,∑ t,w s t*actualPathAux851 u (dec s t)≤r)
local notation "v"=>fun s t=>w s t*actualPathAux851 u (dec s t)

theorem actualMatchingAuxRowNonneg432 (s:S)(t:T s):0≤v s t:=by
  apply mul_nonneg (hw s t)
  unfold actualPathAux851
  split <;> positivity

/-- Literal valid assignment product, same auxiliary cancellation
as original full aggregate. -/
theorem actualValidBareLeAugmentedProduct432(d:∀s,T s):
    actualValidPathBareWeight851 key dec w d≤∏s,v s (d s):=by
  classical
  unfold actualValidPathBareWeight851
  by_cases hv:actualJoinedDecorationValid432 key
      (fun s=>actualChoiceDecoration851 (dec s (d s)))
  · rw [if_pos hv,Finset.prod_mul_distrib,
      actualMatchingAuxOnly851 key (fun s=>dec s (d s)) u hu.ne' hv,mul_one]
  · rw [if_neg hv]
    exact Finset.prod_nonneg (fun s _=>actualMatchingAuxRowNonneg432 dec w u hu hw s (d s))

/-- Fixed physical path-root hit at one actual source slot i.
The real matching validity can only lower this positive sum. -/
theorem actualMatchingDistinguishedSlotHit432(i:S)(hit:∀s,T s→Bool):
    (∑ d:∀s,T s, if hit i (d i) then actualValidPathBareWeight851 key dec w d else 0)≤
    (∑t:T i,if hit i t then v i t else 0)*r^(Fintype.card S-1):=by
  classical
  let vp:∀s,T s→ℝ:=fun s t=>if hs:s=i then
    if hit i (cast (congrArg T hs) t) then v s t else 0
    else v s t
  have hvp:∀s t,0≤vp s t:=by
    intro s t
    by_cases hs:s=i
    · subst s
      by_cases ht:hit i t=true
      · simpa [vp,ht] using actualMatchingAuxRowNonneg432 dec w u hu hw i t
      · simp [vp,ht]
    · simpa [vp,hs] using actualMatchingAuxRowNonneg432 dec w u hu hw s t
  have hpi:∀d:∀s,T s,(if hit i (d i) then ∏s,v s (d s) else 0)=∏s,vp s (d s):=by
    intro d
    by_cases hhit:hit i (d i)=true
    · rw [if_pos hhit]
      apply Finset.prod_congr rfl
      intro s _
      by_cases hs:s=i
      · subst s;simp [vp,hhit]
      · simp [vp,hs]
    · rw [if_neg hhit]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [vp,hhit]
  have hrowp:∀s≠i,∑t:T s,vp s t≤r:=by
    intro s hs
    simpa [vp,hs] using hrow s
  have hri:∑t:T i,vp i t=∑t:T i,if hit i t then v i t else 0:=by simp [vp]
  calc
    _≤∑d:∀s,T s,if hit i (d i) then ∏s,v s (d s) else 0:=by
      apply Finset.sum_le_sum
      intro d _
      split
      · exact actualValidBareLeAugmentedProduct432 key dec w u hu hw d
      · rfl
    _=∑d:∀s,T s,∏s,vp s (d s):=Finset.sum_congr rfl (fun d _=>hpi d)
    _=∏s,∑t:T s,vp s t:=by rw [Fintype.prod_sum]
    _=(∑t:T i,vp i t)*(∏s∈Finset.univ.erase i,∑t:T s,vp s t):=by
      rw [mul_comm,Finset.prod_erase_mul _ (Finset.mem_univ i)]
    _≤(∑t:T i,vp i t)*(∏_s∈Finset.univ.erase i,r):=
      mul_le_mul_of_nonneg_left (Finset.prod_le_prod
        (fun s _=>Finset.sum_nonneg (fun t _=>hvp s t))
        (fun s hs=>hrowp s (Finset.mem_erase.mp hs).1))
        (Finset.sum_nonneg (fun t _=>hvp i t))
    _=_:=by rw [hri,Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ]

/-- Complete hit in a true original path's physical query support.
Repeated hits are overcounted only positively; no one moves a
new support or adds a second physical matching. -/
theorem actualMatchingPopulationRootHit432(hit:∀s,T s→Bool):
    (∑d:∀s,T s,if ∃i,hit i (d i)=true then actualValidPathBareWeight851 key dec w d else 0)≤
      (∑i:S,∑t:T i,if hit i t then v i t else 0)*r^(Fintype.card S-1):=by
  classical
  have hnon:∀d:∀s,T s,0≤actualValidPathBareWeight851 key dec w d:=by
    intro d
    unfold actualValidPathBareWeight851
    split
    · exact Finset.prod_nonneg (fun s _=>hw s (d s))
    · positivity
  calc
    _≤∑d:∀s,T s,∑i:S,if hit i (d i) then actualValidPathBareWeight851 key dec w d else 0:=by
      apply Finset.sum_le_sum
      intro d _
      split
      · rename_i hi
        obtain ⟨i,hi⟩:=hi
        rw [←show (if hit i (d i) then actualValidPathBareWeight851 key dec w d else 0)=
          actualValidPathBareWeight851 key dec w d from if_pos hi]
        exact Finset.single_le_sum (fun j _=>by split; exact hnon d; positivity) (Finset.mem_univ i)
      · exact Finset.sum_nonneg (fun i _=>by split; exact hnon d; positivity)
    _=∑i:S,∑d:∀s,T s,if hit i (d i) then actualValidPathBareWeight851 key dec w d else 0:=Finset.sum_comm
    _≤∑i:S,(∑t:T i,if hit i t then v i t else 0)*r^(Fintype.card S-1):=
      Finset.sum_le_sum (fun i _=>actualMatchingDistinguishedSlotHit432 key dec w u r hu hr hw hrow i hit)
    _=_:=by rw [Finset.sum_mul]

end
end XuGap.MagneticGrid
#print axioms XuGap.MagneticGrid.actualMatchingDistinguishedSlotHit432
#print axioms XuGap.MagneticGrid.actualMatchingPopulationRootHit432
