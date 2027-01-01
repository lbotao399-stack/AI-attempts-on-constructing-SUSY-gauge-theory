import ActualOldStartupMarkedEKOwner432
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Literal old U01 startup failed-face roster and same raw field:
localize the genuine scalar sharp comparison factors to the original
failed physical faces. The one marked factor is removed, not divided
by z. Actual existing RestoredOwner occurrence is unique. No Gaussian
or changed finite law is introduced here. -/
noncomputable section
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open XuGap.ActualFlaggedCorrectionOwner851
open scoped BigOperators
variable {n:ℕ}[NeZero n]

def actualOldSharpScalar432 (η z:ℝ)(U:Config n)(p:OldPlaquetteIndex n):ℝ:=
  if p∈actualOldStartupFailed432 η U then z else 1

def actualOldSharpWeight432 (η z:ℝ)(U:Config n):ℝ:=
  ∏p:OldPlaquetteIndex n,actualOldSharpScalar432 η z U p

def actualOldSharpMarkedScalar432 (η z:ℝ)(U:Config n)(p:OldPlaquetteIndex n):ℝ:=
  if p∈actualOldStartupFailed432 η U then
    ∏q∈(Finset.univ:Finset (OldPlaquetteIndex n)).erase p,
      actualOldSharpScalar432 η z U q
  else 0

theorem actualOldSharpFailedSubset432 (t η:ℝ)(h:t≤η)(U:Config n):
    actualOldStartupFailed432 η U ⊆ actualOldStartupFailed432 t U:=by
  intro p hp
  simp only [actualOldStartupFailed432,Finset.mem_filter,Finset.mem_univ,true_and] at hp ⊢
  exact ⟨hp.1,h.trans_lt hp.2⟩

theorem actualOldSharpScalarBounds432 (η z:ℝ)(hz:0≤z ∧ z≤1)
    (U:Config n)(p:OldPlaquetteIndex n):
    0≤actualOldSharpScalar432 η z U p ∧ actualOldSharpScalar432 η z U p≤1:=by
  unfold actualOldSharpScalar432
  split <;> simp [hz.1,hz.2]

/-- Exact localization: outside the actual original failed-face set
the comparative scalar is exactly one. -/
theorem actualOldSharpWeightOnFailed432 (t η z:ℝ)(h:t≤η)(U:Config n):
    actualOldSharpWeight432 η z U=
      ∏p∈actualOldStartupFailed432 t U,actualOldSharpScalar432 η z U p:=by
  unfold actualOldSharpWeight432
  symm
  refine Finset.prod_subset (Finset.subset_univ _) ?_
  intro p _ hp
  have hn:p∉actualOldStartupFailed432 η U:=by
    intro hη
    exact hp (actualOldSharpFailedSubset432 t η h U hη)
  simp [actualOldSharpScalar432,hn]

/-- Literal derivative in the external scalar z; no derivative of the
original Borel failed-face test or division by z. -/
theorem actualOldSharpWeightDeriv432 (η z:ℝ)(U:Config n):
    HasDerivAt (fun s:ℝ=>actualOldSharpWeight432 η s U)
      (∑p:OldPlaquetteIndex n,actualOldSharpMarkedScalar432 η z U p) z:=by
  have hslot(p:OldPlaquetteIndex n):
      HasDerivAt (fun s:ℝ=>actualOldSharpScalar432 η s U p)
        (if p∈actualOldStartupFailed432 η U then 1 else 0) z:=by
    by_cases hp:p∈actualOldStartupFailed432 η U
    · simpa [actualOldSharpScalar432,hp] using (hasDerivAt_id z)
    · simpa [actualOldSharpScalar432,hp] using (hasDerivAt_const z (1:ℝ))
  have h:=HasDerivAt.fun_finsetProd (u:=Finset.univ)
    (fun p _=>hslot p)
  have he :
      (∑p:OldPlaquetteIndex n,
        (∏q∈(Finset.univ:Finset (OldPlaquetteIndex n)).erase p,
          actualOldSharpScalar432 η z U q) *
          (if p∈actualOldStartupFailed432 η U then 1 else 0)) =
        ∑p:OldPlaquetteIndex n,actualOldSharpMarkedScalar432 η z U p:=by
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp:p∈actualOldStartupFailed432 η U <;>
      simp [actualOldSharpMarkedScalar432,hp]
  simpa only [actualOldSharpWeight432,smul_eq_mul,he] using h

/-- The ORIGINAL raw failed p has an actual touched flag at its
true corner, not a new independently declared seed. -/
theorem actualOldSharpMarkedTouched432 (t η:ℝ)(h:t≤η)(U:Config n)(r:ℕ)
    (p:OldPlaquetteIndex n)(hp:p∈actualOldStartupFailed432 η U):
    actualOldStartupTouched432 (actualOldStartupFlagGeometry432 t U r).flags p:=by
  have ht:=actualOldSharpFailedSubset432 t η h U hp
  have hpos:p.2.1<p.2.2:=(Finset.mem_filter.mp ht).2.1
  have hx:p.1∈actualOldPlaquetteCorners432 p:=by simp [actualOldPlaquetteCorners432]
  have hf:p.1∈(actualOldStartupFlagGeometry432 t U r).flags:=
    Finset.mem_biUnion.mpr ⟨p,ht,hx⟩
  exact ⟨hpos,fun hd=>(Finset.disjoint_left.mp hd) hf hx⟩

/-- The marked scalar takes the one existing physical correction
occurrence and owner of the actual original failed face. This does
not price the subsequent integrated owner/connected coefficient. -/
def actualOldSharpMarkedOccurrence432 (t η:ℝ)(h:t≤η)(U:Config n)(r:ℕ)
    (p:OldPlaquetteIndex n)(hp:p∈actualOldStartupFailed432 η U):
    (actualOldStartupFlagGeometry432 t U r).Correction432:=
  (actualOldStartupFlagGeometry432 t U r).occurrence432 p
    (actualOldSharpMarkedTouched432 t η h U r p hp)

theorem actualOldSharpMarkedOccurrenceUnique432 (t η:ℝ)(h:t≤η)(U:Config n)(r:ℕ)
    (p:OldPlaquetteIndex n)(hp:p∈actualOldStartupFailed432 η U)
    (v:(actualOldStartupFlagGeometry432 t U r).Correction432)(hv:v.1=p):
    v=actualOldSharpMarkedOccurrence432 t η h U r p hp:=
  (actualOldStartupFlagGeometry432 t U r).oneOccurrence432 p
    (actualOldSharpMarkedTouched432 t η h U r p hp) v hv

end
end XuGap.ActualMicroscopicRowsU01
#print axioms XuGap.ActualMicroscopicRowsU01.actualOldSharpWeightDeriv432
#print axioms XuGap.ActualMicroscopicRowsU01.actualOldSharpMarkedOccurrenceUnique432
