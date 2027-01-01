import ChargeLimit.GLInverse

/-! Right multiplication by the inverse insertion jet cancels the two first transfers and the full mixed derivative. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}
variable {A B D : Type} [Fintype A]
  [DecidableEq A]

theorem inverse_rules {P : Jet A A} {F : Symbol A}
    (h₀ : P.base r h u * F r h u = 1)
    (h₁ : P.base r h (u+w) * F r h (u+w) = 1) :
    let Y := P.mul (inverseJet P F)
    Y.base r h u = 1 ∧ Y.hop r h u w = 0 ∧ Y.both r h u w = 0 := by
  refine ⟨h₀,?_,?_⟩
  · simp only [Jet.mul,inverseJet,inverseHop,mul_neg,← Matrix.mul_assoc,h₁,Matrix.one_mul,
      neg_add_cancel]
  simp only [Jet.mul,inverseJet,mul_neg,← Matrix.mul_assoc,h₀,Matrix.one_mul]
  abel

lemma ghost_rules (l : ℝ) (i : Fin 4) (hu : Safe r h u) (hv : Safe r h (u+w)) :
    let G := ghost l i
    let Y := G.mul (inverseJet G scalarInv)
    Y.base r h u = 1 ∧ Y.hop r h u w = 0 ∧ Y.both r h u w = 0 :=
  inverse_rules (scalar_inverse l i hu) (scalar_inverse l i hv)

end ChargeLimit.VectorLoop
