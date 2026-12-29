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

/-- A deterministic bound on a column Gram matrix, tested on its own column. -/
theorem test_column (F : α → E) (g : E) {K : ℝ} (hK : 0 ≤ K)
    (cap : ∀ x : α → ℝ, ‖∑ i, x i • F i‖^2 ≤ K * ∑ i, x i ^ 2) :
    ∑ i, ⟪F i,g⟫_ℝ ^ 2 ≤ K * ‖g‖ ^ 2 := by
  let a (i : α) := ⟪F i,g⟫_ℝ
  let u := ∑ i, a i • F i
  let v := ∑ i, a i ^ 2
  have ep : ⟪u,g⟫_ℝ = v := by
    unfold u v
    rw [sum_inner]
    exact sum_congr rfl fun i _ => by rw [real_inner_smul_left]; exact (sq _).symm
  have p : v ≤ ‖u‖ * ‖g‖ := ep ▸ real_inner_le_norm u g
  have hv : 0 ≤ v := by unfold v; positivity
  change v ≤ _
  rcases hv.eq_or_lt with he|hp
  · rw [← he]; positivity
  apply le_of_mul_le_mul_left _ hp
  calc
    v * v ≤ (‖u‖ * ‖g‖)^2 := by rw [←sq]; exact pow_le_pow_left₀ hv p _
    _ = ‖u‖^2 * ‖g‖^2 := mul_pow _ _ _
    _ ≤ (K * v) * ‖g‖^2 :=
      mul_le_mul_of_nonneg_right (cap a) (sq_nonneg _)
    _ = v * (K * ‖g‖^2) := by ring

theorem cross_gram (F : α → E) (G : β → E) {K T : ℝ} (hK : 0 ≤ K)
    (cap : ∀ x : α → ℝ, ‖∑ i, x i • F i‖^2 ≤ K * ∑ i, x i ^ 2)
    (mass : ∑ j, ‖G j‖ ^ 2 ≤ T) :
    ∑ i, ∑ j, ⟪F i,G j⟫_ℝ ^ 2 ≤ K * T := by
  rw [sum_comm]
  refine le_trans (sum_le_sum fun j _ => test_column F (G j) hK cap) ?_
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left mass hK

theorem large_root_count (N : ℕ) (δ : ℝ) (p : α → ℝ)
    (budget : ∑ i, p i ≤ 1) (hd : 1 < ((N:ℝ)+1)*δ^2)
    (large : ∀ i, δ^2 ≤ p i) : Fintype.card α ≤ N := by
  have h : (Fintype.card α:ℝ)*δ^2 ≤ 1 := by
    simpa using (sum_le_sum (s:=univ) fun i _ => large i).trans budget
  by_contra! hr
  have e : (N:ℝ)+1 ≤ Fintype.card α := by exact_mod_cast (Nat.succ_le_of_lt hr)
  linarith [mul_le_mul_of_nonneg_right e (sq_nonneg δ)]

theorem uniform_diagonal (F G : α → E) :
    (∑ i, |⟪F i,G i⟫_ℝ|)^2 ≤ (∑ i, ‖F i‖^2) * ∑ i, ‖G i‖^2 := by
  refine le_trans (pow_le_pow_left₀ (by positivity)
    (sum_le_sum (s:=univ) fun i _ => abs_real_inner_le_norm (F i) (G i)) 2) ?_
  exact sum_mul_sq_le_sq_mul_sq univ _ _

#print axioms Overlap.Conditional.test_column
#print axioms Overlap.Conditional.cross_gram
#print axioms Overlap.Conditional.large_root_count
#print axioms Overlap.Conditional.uniform_diagonal

end Overlap.Conditional
