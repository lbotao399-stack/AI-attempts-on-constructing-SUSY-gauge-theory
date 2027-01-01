import ColumnTwist.Law
import ColumnTwist.Orbit

/-! The original product functional integrated on a momentum cover. A zero measure exception, including an omitted momentum, has no effect on the character or on diagonal colour copies. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter
namespace ColumnTwist

open MeasureTheory
variable {Ω Q : Type} [MeasurableSpace Ω] [Fintype Q] [DecidableEq Q]
    (μ : Measure Ω) (S : Ω → Stencil Q)

def averaged (p q : Factor) : ℂ := ∫ t, covariance (S t) p q ∂μ

theorem cover_type (p q : Factor) (h : averaged μ S p q ≠ 0) :
    kind q = (kind p).map Bool.not := by
  by_contra e
  have z (t : Ω) : covariance (S t) p q = 0 :=
    by_contra fun a => e (cross_only _ _ _ a)
  apply h
  simp [averaged,z]

theorem cover_balance : Balanced (averaged μ S) := kind_bound _ (cover_type μ S)

theorem cover_parity : Parity (averaged μ S) := by
  intro p q t
  rw [cover_type μ S p q t]
  cases kind p <;> rfl

theorem cover_copies {B : Ω → Letter → Letter → ℂ} (h : ∀ᵐ t ∂μ, covariance (S t) = copies (B t)) :
    averaged μ S = copies (fun p q => ∫ t, B t p q ∂μ) := by
  ext p q
  have e : averaged μ S p q = ∫ t, copies (B t) p q ∂μ := by
    apply integral_congr_ae
    filter_upwards [h] with t ht
    exact congrFun (congrFun ht p) q
  rw [e]
  by_cases u : p.2 = q.2 <;> simp [copies,u]

end ColumnTwist

#print axioms ColumnTwist.cover_type
#print axioms ColumnTwist.cover_balance
#print axioms ColumnTwist.cover_parity
#print axioms ColumnTwist.cover_copies
