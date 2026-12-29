import XuGap.OriginalShortGaussianDiagRec851
import XuGap.OriginalShortOrderedWick851
namespace XuGap.NativeSchwartz
noncomputable section
open scoped BigOperators
variable {ι:Type} [Fintype ι] [DecidableEq ι]
omit [Fintype ι] [DecidableEq ι] in
/-- Original ordered occurrence choices enumerate ALL positions,
including repeated labels. Bosonic Wick uses these choices with + sign. -/
theorem originalShortPairChoicePartners851 (L:List ι):
    (originalShortPairChoices851 L).map (fun c=>c.partner)=L:=by
  induction L with
  | nil=>rfl
  | cons a L ih=>simp [originalShortPairChoices851,List.map_map,Function.comp_def,ih]
omit [Fintype ι] in
theorem originalShortPairChoiceCount851 (L:List ι)(c:OriginalShortPairChoice851 ι)
    (hc:c∈originalShortPairChoices851 L)(j:ι):
    L.count j=c.rest.count j+(if c.partner=j then 1 else 0):=by
  induction L generalizing c with
  | nil=>simp [originalShortPairChoices851] at hc
  | cons a L ih=>
    simp only [originalShortPairChoices851,List.mem_cons,List.mem_map] at hc
    rcases hc with he|⟨v,hv,rfl⟩
    · subst c;simp [List.count_cons,beq_iff_eq,add_comm]
    · have hh:=ih v hv
      simp only [List.count_cons,beq_iff_eq]
      rw [hh]
      omega
variable (q:ι→ℝ)(hq:∀ j,0<q j)
 (i:ι)(L:List ι)
/-- Removing any occurrence of the same coordinate has the same actual
Gaussian diagonal content; this uses literal count, not replacement
of distinct physical time/spin label positions. -/
theorem originalShortGaussianEraseChoice851 (c:OriginalShortPairChoice851 ι)
    (hc:c∈originalShortPairChoices851 L)(he:c.partner=i):
    originalShortGaussianDiagRead851 q c.rest=originalShortGaussianDiagRead851 q (L.erase i):=by
  unfold originalShortGaussianDiagRead851
  apply Finset.prod_congr rfl
  intro j hj
  have hh:=originalShortPairChoiceCount851 L c hc j
  rw [he] at hh
  have hcount:c.rest.count j=(L.erase i).count j:=by
    by_cases h:i=j
    · subst j;simp at hh;rw [List.count_erase_self];omega
    · simp [h] at hh
      rw [List.count_erase_of_ne (Ne.symm h)]
      exact hh.symm
  rw [hcount]
include hq in
/-- Full ordered bosonic Wick recurrence on actual diagonal Gaussian
moments. The fermion choice sign is deliberately NOT used; every
partner contributes + covariance of that same actual coordinate. -/
theorem originalShortGaussianWickStep851:
    originalShortGaussianDiagRead851 q (i::L)=
      ((originalShortPairChoices851 L).map (fun c=>(if c.partner=i then (q i)⁻¹ else 0)*originalShortGaussianDiagRead851 q c.rest)).sum:=by
  rw [originalShortGaussianDiagRec851 q hq i L]
  let V:=originalShortGaussianDiagRead851 q (L.erase i)
  have he:(originalShortPairChoices851 L).map (fun c=>(if c.partner=i then (q i)⁻¹ else 0)*originalShortGaussianDiagRead851 q c.rest)=
    (originalShortPairChoices851 L).map (fun c=>(if c.partner=i then (q i)⁻¹*V else 0)):=by
    apply List.map_congr_left
    intro c hc
    by_cases h:c.partner=i
    · simp [h,V,originalShortGaussianEraseChoice851 q i L c hc h]
    · simp [h]
  rw [he]
  have hh:(originalShortPairChoices851 L).map (fun c=>if c.partner=i then (q i)⁻¹*V else 0)=
      L.map (fun c=>if c=i then (q i)⁻¹*V else 0):=by
    calc
      _=( (originalShortPairChoices851 L).map (fun c=>c.partner)).map (fun c=>if c=i then (q i)⁻¹*V else 0):=by rw [List.map_map];rfl
      _=_:=by rw [originalShortPairChoicePartners851]
  rw [hh]
  have hsaux:(L':List ι)→(v:ℝ)→((L'.map (fun c=>if c=i then v else 0)).sum)=((L'.count i:ℕ):ℝ)*v:=by
    intro L' v
    induction L' with
    | nil=>simp
    | cons a L' ih=>
      by_cases h:a=i
      · subst a;simp [ih,Nat.cast_add,add_mul,add_comm]
      · simp [h,ih,List.count_cons_of_ne h]
  rw [hsaux L ((q i)⁻¹*V)]
  unfold V
  ring
#print axioms originalShortPairChoicePartners851
#print axioms originalShortPairChoiceCount851
#print axioms originalShortGaussianEraseChoice851
#print axioms originalShortGaussianWickStep851
end
end XuGap.NativeSchwartz
