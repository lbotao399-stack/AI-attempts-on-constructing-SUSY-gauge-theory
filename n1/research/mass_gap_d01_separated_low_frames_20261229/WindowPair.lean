import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.Separated
set_option maxHeartbeats 1000000

variable {ι : Type} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The full ket can be used before selecting output coefficients.
The price D is physical distance plus the lattice spacing. -/
theorem position_price (s : Finset ι) (K : ι → ℂ) (W : ι → E) (D P : ι → ℝ)
    (L : ℝ) (d : ∀ i ∈ s, D i ≠ 0)
    (paid : ∀ i ∈ s, ‖W i‖^2 ≤ 4 * L * P i) :
    ‖∑ i ∈ s, K i • W i‖^2 ≤
      (∑ i ∈ s, (‖K i‖ / D i)^2) * (4 * L * ∑ i ∈ s, D i ^ 2 * P i) := by
  have t : ‖∑ i ∈ s, K i • W i‖ ≤ ∑ i ∈ s, ‖K i‖ / D i * (D i * ‖W i‖) := by
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl ?_)
    intro i hi
    rw [norm_smul, ← mul_assoc, div_mul_cancel₀ _ (d i hi)]
  refine (pow_le_pow_left₀ (norm_nonneg _) t 2).trans ?_
  refine (Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖K i‖ / D i)
    (fun i => D i * ‖W i‖)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro i hi
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left (paid i hi) (sq_nonneg (D i))).trans_eq (by ring)

/-- Two-excitation lower bounds in all four partner choices imply
supermultiplicativity of the two complete lines. -/
theorem opposite {L P A B w₁ w₂ w₃ w₄ : ℝ}
    (id : w₁ + w₂ + w₃ + w₄ = 2 * L * P + 2 * A * B)
    (h₁ : A * B ≤ w₁) (h₂ : A * B ≤ w₂) (h₃ : A * B ≤ w₃) (h₄ : A * B ≤ w₄)
    (h : 0 ≤ A * B) :
    A * B ≤ L * P ∧ w₁ ≤ 4 * L * P := by
  constructor <;> linarith

/-- A cut on either microscopic factor is enough in each spatial cell.
The estimates may use different signs in different cells. -/
theorem cell_sum (s : Finset ι) (r : ℝ) (hr : 0 ≤ r)
    (m a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (small : ∀ i ∈ s, m i ≤ r * a i ∨ m i ≤ r * b i)
    {p q : ℝ} (pa : ∑ i ∈ s, a i ≤ p) (pb : ∑ i ∈ s, b i ≤ q) :
    ∑ i ∈ s, m i ≤ r * (p+q) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add pa pb) hr)
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro i hi
  rcases small i hi with t|t
  · exact t.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hb i hi)) hr)
  · exact t.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (ha i hi)) hr)

/-- The power two in four dimensions follows directly from a
counting L4 bound, with no dimension factor for the orthogonal span. -/
theorem lfour_cell (s : Finset ι) (v : ι → ℝ) {c A : ℝ}
    (size : (s.card : ℝ) ≤ c) (four : (∑ i ∈ s, v i ^ 4) ≤ A) :
    (∑ i ∈ s, v i ^ 2)^2 ≤ c * A := by
  have t := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => v i ^ 2)
  simp only [one_mul,one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, ← pow_mul] at t
  have p : 0 ≤ c := (Nat.cast_nonneg _).trans size
  have hv : 0 ≤ ∑ i ∈ s, v i ^ 4 := by
    refine Finset.sum_nonneg ?_
    intro i _
    rw [show v i ^ 4 = (v i ^ 2)^2 by ring]
    exact sq_nonneg _
  exact t.trans (mul_le_mul size four hv p)

#print axioms Overlap.Separated.position_price
#print axioms Overlap.Separated.opposite
#print axioms Overlap.Separated.cell_sum
#print axioms Overlap.Separated.lfour_cell

end Overlap.Separated
