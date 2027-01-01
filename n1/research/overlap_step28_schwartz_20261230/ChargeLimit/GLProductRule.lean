import ChargeLimit.GLPhaseStar

/-! The ordered difference of transports factors into two curl terms. The order sign remains inside the double sum. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}
variable {p q : Fin 4}
open Complex (I)
variable {α δ x y X Y J K : ℂ}

lemma distribute (A B P : Vec) (α γ : ℂ) :
    (∑ p, ∑ q, A p * B q * (α * (P q - P p) - γ * (α / 2 * order p q))) =
      (∑ p, A p) * (α * ∑ q, B q * P q) +
      (-α * ∑ p, A p * P p) * (∑ q, B q) -
      α / 2 * γ * ∑ p, ∑ q, A p * B q * order p q := by
  rw [← mul_assoc (∑ p, A p) α,mul_comm ((∑ p, A p)*α),mul_comm (-α*∑ p, A p * P p)]
  simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

end ChargeLimit.VectorLoop
