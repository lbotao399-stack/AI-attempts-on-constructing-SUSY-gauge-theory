import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.SeaMass
set_option maxHeartbeats 1000000


/-! Positive mixtures of fixed occupied subsets. The norm of a mixture
is bounded by a linear evaluation. Equality is not assumed for the
mixture. -/

variable {α : Type*} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem dominated_vector (s : Finset α) (v : α → V) (w r : α → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, ‖v i‖ ≤ r i) :
    ‖∑ i ∈ s, w i • v i‖ ≤ ∑ i ∈ s, w i * r i := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw i hi)]
  exact mul_le_mul_of_nonneg_left (hr i hi) (hw i hi)

theorem positive_mixture (s : Finset α) (p q w : α → ℝ) (v : α → V)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (h : ∀ i ∈ s, ‖v i‖^2 ≤ p i * q i) :
    ‖∑ i ∈ s, w i • v i‖^2 ≤
        (∑ i ∈ s, w i * p i) * (∑ i ∈ s, w i * q i) := by
  let x := fun i ↦ w i * p i
  let y := fun i ↦ w i * q i
  have hx : ∀ i, 0 ≤ x i := fun i ↦ mul_nonneg (hw i) (hp i)
  have hy : ∀ i, 0 ≤ y i := fun i ↦ mul_nonneg (hw i) (hq i)
  have bound : ‖∑ i ∈ s, w i • v i‖ ≤ Real.sqrt (∑ i ∈ s, x i) *
      Real.sqrt (∑ i ∈ s, y i) := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun i hi ↦ ?_) (Real.sum_sqrt_mul_sqrt_le s hx hy)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw i), ← Real.sqrt_mul (hx i)]
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left (h i hi) (sq_nonneg _)).trans_eq
      (by unfold x y; ring)
  have he := pow_le_pow_left₀ (norm_nonneg _) bound 2
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ hx i),
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ hy i)] at he
  exact he

theorem strict_mixture {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Real.sqrt (p^2 + q^2) < p+q := by
  apply (Real.sqrt_lt (by positivity) (by positivity)).2
  nlinarith [mul_pos hp hq]

/-- Removing a common scalar before division only uses
bounds on the residual quotient. -/
theorem normalized_difference (x y : V) (t M ε : ℝ)
    (ht : 1/2 ≤ t) (he : |1-t| ≤ ε) (hx : ‖x-y‖ ≤ ε) (hy : ‖y‖ ≤ M) :
    ‖t⁻¹ • x - y‖ ≤ 2 * (ε + ε * M) := by
  have ht' : 0 < t := by linarith
  have hi : |t⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr ht'), inv_le_iff_one_le_mul₀ ht']
    linarith
  have he' := (norm_nonneg _).trans hx
  have id : t⁻¹ • x - y = t⁻¹ • (x - y + (1-t) • y) := by
    rw [sub_smul, one_smul, ← add_sub_assoc, sub_add_cancel, smul_sub,
      inv_smul_smul₀ ht'.ne']
  rw [id, norm_smul, Real.norm_eq_abs]
  refine mul_le_mul hi ?_ (norm_nonneg _) (by norm_num)
  refine (norm_add_le _ _).trans (add_le_add hx ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul he hy (norm_nonneg _) he'

#print axioms Overlap.SeaMass.dominated_vector
#print axioms Overlap.SeaMass.positive_mixture
#print axioms Overlap.SeaMass.strict_mixture
#print axioms Overlap.SeaMass.normalized_difference

end Overlap.SeaMass
