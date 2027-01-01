import ActualOldUncutPhysicalMixedPairCoreUnified432
import ActualOrdinaryCorrectedWholeGramCoreUnified432

/-! Literal old physical uncut M/N on normalized-color mesh modes.
Only the genuine analytic symbol receipts enter the mode read.
All physical and color counts paid by the actual finite equivalences. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualSixPhysicalRows851
open scoped BigOperators Matrix
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredComplement M.val

def actualOldPhysicalComplexAction432 {I J:Type}[Fintype J](A:Matrix I J ℝ)(z:J→ℂ):I→ℂ:=
  fun i=>∑j,(A i j:ℂ)*z j

def actualOldFullCoarseBasis432(a:HistAlias M.val)(v:HistDoubledTwo)(c:Fin 3):CC C→ℂ:=
  actualOldUncutCoarseMode432 (actualPhysicalCenteredMeshIndex432 M a) v c

def actualOldPhysicalInner432 {I:Type}[Fintype I](f g:I→ℂ):ℂ:=∑i,star (f i)*g i

def actualOldMeshP432(a:HistAlias M.val):HistMomentum:=
  fun i=>(actualPhysicalMeshMomentum432 M (actualPhysicalCenteredMeshIndex432 M a) i:ℂ)

theorem actualOldColorDeltaPair432 (f g:ℂ)(c d:Fin 3):
    (∑k:Fin 3,star (f*(if k=c then 1 else 0))*(g*(if k=d then 1 else 0)))=
      if c=d then star f*g else 0:=by
  classical
  by_cases h:c=d
  · subst d
    rw [Finset.sum_eq_single c]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  · simp only [if_neg h]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi:i=c
    · subst i; simp [h]
    · simp [hi]

theorem actualOldColorProductPair432 {X A:Type}[Fintype X][Fintype A]
    (f g:X→A→ℂ)(c d:Fin 3):
    (∑q:X×A×Fin 3,star (f q.1 q.2.1*(if q.2.2=c then 1 else 0))*
      (g q.1 q.2.1*(if q.2.2=d then 1 else 0)))=
      if c=d then ∑x:X,∑a:A,star (f x a)*g x a else 0:=by
  classical
  simp_rw [Fintype.sum_prod_type,actualOldColorDeltaPair432]
  by_cases h:c=d <;> simp [h]

theorem actualOldModeShapePair432 {A:Type}[Fintype A][DecidableEq A]
    (a b:HistAlias M.val)(f g:A→ℂ):
    (∑x:Site M.val,∑i:A,star (actualOldNativeDFT432 M a x*f i)*
      (actualOldNativeDFT432 M b x*g i))=
      (if a=b then (M.val:ℂ)^4 else 0)*(∑i:A,star (f i)*g i):=by
  calc
    _=∑x:Site M.val,(star (actualOldNativeDFT432 M a x)*actualOldNativeDFT432 M b x)*
        (∑i:A,star (f i)*g i):=by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [star_mul]
      ring
    _=_:=by rw [←Finset.sum_mul,actualOldNativeDFTInner432]

theorem actualOldNativeDFTAsPeriodicWave432(a:HistAlias M.val)(x:Site M.val):
    actualOldNativeDFT432 M a x=actualOldNativePeriodicWave432
      (actualPhysicalCenteredMeshIndex432 M a) x:=rfl

theorem actualOldFullCoarseBasisPair432(a b:HistAlias M.val)(v w:HistDoubledTwo)(c d:Fin 3):
    actualOldPhysicalInner432 (actualOldFullCoarseBasis432 a v c)
      (actualOldFullCoarseBasis432 b w d)=
      if a=b ∧ v=w ∧ c=d then (M.val:ℂ)^4 else 0:=by
  classical
  let f:=fun (x:Site M.val)(i:HistDoubledTwo)=>actualOldNativeDFT432 M a x*(if i=v then (1:ℂ) else 0)
  let g:=fun (x:Site M.val)(i:HistDoubledTwo)=>actualOldNativeDFT432 M b x*(if i=w then (1:ℂ) else 0)
  have hEq:actualOldPhysicalInner432 (actualOldFullCoarseBasis432 a v c)
      (actualOldFullCoarseBasis432 b w d)=
      ∑q:Site M.val×HistDoubledTwo×Fin 3,star (f q.1 q.2.1*(if q.2.2=c then 1 else 0))*
        (g q.1 q.2.1*(if q.2.2=d then 1 else 0)):=by
    unfold actualOldPhysicalInner432
    apply Fintype.sum_equiv (actualOldCoarseColoredModeEquiv432 M)
    intro q
    rfl
  rw [hEq,actualOldColorProductPair432]
  by_cases hc:c=d
  · subst d
    simp only [if_true]
    change (∑x:Site M.val,∑i:HistDoubledTwo,
      star (actualOldNativeDFT432 M a x*(if i=v then 1 else 0))*
        (actualOldNativeDFT432 M b x*(if i=w then 1 else 0)))=_
    rw [actualOldModeShapePair432]
    by_cases hv:v=w
    · subst w
      have hs:(∑i:HistDoubledTwo,star (if i=v then (1:ℂ) else 0)*(if i=v then 1 else 0))=1:=by
        simp
      simp [hs]
    · have hs:(∑i:HistDoubledTwo,star (if i=v then (1:ℂ) else 0)*(if i=w then 1 else 0))=0:=by
        apply Finset.sum_eq_zero
        intro i _
        by_cases hi:i=v
        · subst i; simp [hv]
        · simp [hi]
      simp [hs,hv,Ne.symm hv]
  · simp [hc]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldFullCoarseBasisPair432
