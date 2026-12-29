import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.Conditional
set_option maxHeartbeats 1000000


open Finset
open scoped InnerProductSpace
variable {ι α β E : Type*} [Fintype ι] [Fintype α] [Fintype β]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One outcome controls all errors with the average total cost. -/
theorem simultaneous_point [Nonempty ι] (d : α → ι → ℝ) (p : α → ℝ)
    (cap : ∀ j, ∑ i, d j i ≤ (Fintype.card ι:ℝ) * p j) :
    ∃ i, ∑ j, d j i ≤ ∑ j, p j := by
  by_contra! h
  have e : (Fintype.card ι : ℝ) * ∑ j, p j < ∑ i, ∑ j, d j i := by
    simpa using (sum_lt_sum_of_nonempty (s:=univ) univ_nonempty fun i _ => h i)
  rw [sum_comm,mul_sum] at e
  exact (not_le.mpr e) (sum_le_sum fun j _ => cap j)

/-- Unnormalized finite orthogonality for the site signs. -/
theorem signed_second (χ : α → ι → ℝ) (a : α → ℝ)
    (diag : ∀ v, ∑ i, χ v i * χ v i = (Fintype.card ι:ℝ))
    (off : ∀ u v, u ≠ v → ∑ i, χ u i * χ v i = 0) :
    ∑ i, (∑ v, a v * χ v i)^2 = (Fintype.card ι:ℝ) * ∑ v, a v ^ 2 := by
  let b (u v : α) (i : ι) := a u * a v * (χ u i * χ v i)
  have e (i : ι) : (∑ v, a v * χ v i)^2 = ∑ u, ∑ v, b u v i := by
    rw [sq, sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun v _ => by unfold b; ring
  simp only [e]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm, sum_eq_single u]
  · unfold b
    rw [←mul_sum,diag]
    ring
  · intro v _ h
    unfold b
    rw [←mul_sum,off u v (Ne.symm h),mul_zero]
  · simp

theorem signed_first (χ : α → ι → ℝ) (a : α → ℝ) {t : ℝ}
    (diag : ∀ v, ∑ i, χ v i * χ v i = (Fintype.card ι:ℝ))
    (off : ∀ u v, u ≠ v → ∑ i, χ u i * χ v i = 0)
    (ht : 0 ≤ t) (cap : ∑ v, a v ^ 2 ≤ t ^ 2) :
    ∑ i, |∑ v, a v * χ v i| ≤ (Fintype.card ι:ℝ) * t := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1:ℝ))
    (fun i => |∑ v, a v * χ v i|)
  simp only [one_mul,sq_abs,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,
    signed_second χ a diag off] at h
  have g := mul_le_mul_of_nonneg_left cap (sq_nonneg (Fintype.card ι:ℝ))
  have u : 0 ≤ (Fintype.card ι:ℝ) * t := by positivity
  nlinarith

/-- Orthogonality after grouping the two possible orientations. -/
theorem grouped_rotation (A B : α → E) (d : α → ℝ)
    (orth : ∀ i j, i ≠ j → ⟪A i+B i,A j+B j⟫_ℝ = 0)
    (cap : ∀ i, ‖A i‖^2 + ‖B i‖^2 ≤ d i) :
    ‖∑ i, (A i+B i)‖^2 ≤ 2 * ∑ i, d i := by
  rw [←real_inner_self_eq_norm_sq,sum_inner,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [inner_sum,sum_eq_single i,real_inner_self_eq_norm_sq]
  · have h := norm_add_le (A i) (B i)
    nlinarith [cap i,sq_nonneg (‖A i‖-‖B i‖),norm_nonneg (A i+B i)]
  · intro j _ h
    exact orth i j (Ne.symm h)
  · simp

#print axioms Overlap.Conditional.simultaneous_point
#print axioms Overlap.Conditional.signed_second
#print axioms Overlap.Conditional.signed_first
#print axioms Overlap.Conditional.grouped_rotation

end Overlap.Conditional
