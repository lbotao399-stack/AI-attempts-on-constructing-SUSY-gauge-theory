import LatticeCharacter.Comparison
import LatticeCharacter.Residual
import FixedWords.Unorder

/-! Pass to the genuinely ordered zero-mass contact rule. All coefficients, means and selectors are those of the same programme. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate
open GoT LatticeGap LatticeGap.Xi LatticeDag.Symmetry
open LatticeDag LatticeDag.Xi LatticeDag.Compact
open LatticeDag.BoundsSplit
namespace LatticeCharacter

variable {P : Programme} {D : BoundsSplit.Notes P.tr} {o : Ordered.Fields P}
  {X : Xi.Auxiliary P}

abbrev zeroWords {P : Programme} (o : Ordered.Fields P) :=
  Ordered.corrAO (Ordered.atZero o.R0)

theorem near_ordered (ren : OneMap.Renorm X D)
    (contact : Ordered.ContactIsLowerN (tr := massless P.tr) D.G D.R D.z (Ordered.atZero o.R0) o.z0)
    (many : Ordered.ManyFieldsO (o.notes D)) :
    Ordered.Near P.tr (corr0 X) (zeroWords o) := by
  have hC := ren.conventions
  have hz : ∀ i N V, D.z i N V 0 = 0 := fun i N V => (hC.linear i N V).map_zero
  have w := FixedWords.many_N (D := o.notes D) hz contact many
  have a : Ordered.Near (massless P.tr) (corrA D.R) (zeroWords o) :=
    Ordered.near_mean (Ordered.vac_zero P) hC.span contact (Ordered.bounded_many w)
  rw [← Ordered.atZero_eq ren.atZero] at a
  exact a

theorem invariant_ordered (ren : OneMap.Renorm X D)
    (contact : Ordered.ContactIsLowerN (tr := massless P.tr) D.G D.R D.z (Ordered.atZero o.R0) o.z0)
    (many : Ordered.ManyFieldsO (o.notes D)) (zero : MassZero X) :
    Invariant X lQuarter ↔ ChargeTwo P D.G (zeroWords o) :=
  (invariant_iff ren.fields ren.conventions.span zero).trans
    ((change_array zero).symm.trans (change_near (near_ordered ren contact many)))

end LatticeCharacter

#print axioms LatticeCharacter.near_ordered
#print axioms LatticeCharacter.invariant_ordered
