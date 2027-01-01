import ChargeLimit.GreenInverse
import ChargeLimit.GreenMass

/-! The total absolute row sum and all exterior absolute row sums are uniformly bounded before choosing the volume. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Bounds
variable (L : Bounds c) {X Y Z : Field N}

lemma row (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) (i : Index N) :
    massRow (L.green hs hx) i ≤ L.total := row_le L.total_pos.le (L.bound hs hx) i

lemma remainder (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) (i : Index N) (n : ℕ) :
    farRow (L.green hs hx) i n ≤ L.gain n * L.total :=
  far_le (mul_nonneg (L.gain_pos _).le L.total_pos.le) n (fun _ he => L.outside hs hx he)

theorem rows_exp :
    ∃ D q : ℝ, 0 < D ∧ 0 < q ∧ q < 1 ∧ ∀ (N : ℕ+) (s : ℝ) (X : Field N)
      (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) (i : Index N) (n : ℕ),
      farRow (L.green hs hx) i n ≤ D * q^n := by
  obtain ⟨D,hD,h⟩ := L.exponential
  refine ⟨D*L.total,L.decay,mul_pos hD L.total_pos,L.decay_pos,L.decay_lt,?_⟩
  intro N s X hs hx i n
  rw [mul_right_comm D L.total]
  exact (L.remainder hs hx i n).trans (mul_le_mul_of_nonneg_right (h n) L.total_pos.le)

end Bounds

end ChargeLimit.Chart
