import LatticeDag.Prescriptions

/-!
# The conditions on the scalar can hold together

The exact mean value of a field, taken as the scalar of the notes, satisfies all clauses of `OneMap.Renorm` about the scalar. Three facts about the lattice are used: the vacuum
integral is not 0, the leaf `GridTranslation D.raw`, and the reflection of a mean value (`ScalarReflection D.mean`), which is a change of variables. So the clauses do not contradict each
other. The notes use another scalar, the average of their extracted scalar terms.
-/

namespace LatticeDag.OneMap
open Filter Topology GoT LatticeGap LatticeDag.Symmetry
open XuGap.ActualFiniteSU2OverlapU01

variable {tr : Trajectory}

theorem meanScalar_linear (R : Renormalization (BoundsSplit.massless tr)) (i N : ℕ) (V : Label) :
    IsLinearMap ℂ (BoundsSplit.meanScalar R i N V) where
  map_add f g := by
    unfold BoundsSplit.meanScalar
    rw [← Compact.expect_add _ _ (Compact.good_smear R i N V f) (Compact.good_smear R i N V g)]
    exact congrArg _ (Compact.smear_add_right R i N V f g)
  map_smul c f := by
    unfold BoundsSplit.meanScalar
    rw [smul_eq_mul, ← Compact.expect_smul]
    exact congrArg _ (Compact.smear_smul_right R i N c V f)

theorem meanScalar_odd {R : Renormalization (BoundsSplit.massless tr)} (h : Covariant R) {V : Label} (e : lpar V = -V) (i N : ℕ) (f : GoT.Test) :
    BoundsSplit.meanScalar R i N V f = 0 :=
  Exchange.expect_odd _ _ fun U => Exchange.smear_par R i N (ren_par h 1 (by simpa [ZMod.val_one] using e) i N) f U

theorem renorm_mean {P : Programme} {X : Xi.Auxiliary P} {D : BoundsSplit.Notes P.tr} (h : Renorm X D)
    (hv : ∀ᶠ i in atTop, ∀ᶠ N in atTop, BoundsSplit.vac (BoundsSplit.massless P.tr) i N ≠ 0)
    (t : BoundsSplit.GridTranslation D.raw) (r : BoundsSplit.ScalarReflection D.mean) : Renorm X D.mean where
  fields := h.fields
  notes := h.notes
  atZero := h.atZero
  generators := h.generators
  reflection := h.reflection
  scalar _ e i N f := meanScalar_odd h.notes e i N f
  linear := meanScalar_linear D.R
  shift := ⟨BoundsSplit.scalarTranslation_mean t, r, BoundsSplit.scalarCentred_mean hv⟩
  plus := h.plus

end LatticeDag.OneMap
