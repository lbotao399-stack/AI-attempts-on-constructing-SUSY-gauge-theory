import PairObserver.Bounded
import PairObserver.Cost

/-! Two budgets on the same fine endpoint partitions. No commutation is required after elimination. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset
open scoped Matrix.L2OpNorm InnerProductSpace
variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
open VacuumRank
variable (E : Resolution ι σ)
  {α : Type} [Fintype α] [DecidableEq α]
  {K : Matrix ι ι ℂ} {U : Matrix α ι ℂ} {J : Matrix α α ℂ}
  (x y : vec ι) {m : ℝ}

theorem charged_var (h : ∀ i, E.P i * K = K * E.P i) :
    variation E (conditioned K U J) x y ≤
      ‖act Kᴴ x‖ * ‖y‖ * factor K U J := by
  let A := response K U J
  have a : Real.sqrt (size (Uᴴ * A)) ≤ ‖U‖ * Real.sqrt (size A) := by
    have b := Real.sqrt_le_sqrt (size_product Uᴴ A)
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
      l2_opNorm_conjTranspose] at b
  rw [occupied,move_left E K x y _ h]
  refine (var_sub _ _ _ _ _).trans ?_
  rw [factor,mul_add,mul_one]
  refine add_le_add (var_id _ _ _) ?_
  exact (var_hs _ _ _ _).trans (mul_le_mul_of_nonneg_left a (by positivity))

theorem uniform_var (h : ∀ i, E.P i * K = K * E.P i)
    (hm : 0 < m) (r : K + Kᴴ = (2 * (m:ℂ)) • (K * Kᴴ))
    (g : J * gram K U = 1) :
    m * variation E (conditioned K U J) x y ≤
      ‖x‖ * ‖y‖ * (1 + Real.sqrt (Fintype.card α)) := by
  let A := response K U J
  have d := diameter hm r (conditional_mirror K U J g r)
  have c : conditioned K U J = K - (K * Uᴴ) * A := by
    rw [occupied, Matrix.mul_sub, Matrix.mul_one,Matrix.mul_assoc]
  rw [c,sub_sub_cancel] at d
  rw [c]
  refine (mul_le_mul_of_nonneg_left ((var_sub _ _ _ _ _).trans
    (add_le_add (var_operator E K x y h) (narrow_var E x y (K * Uᴴ) A))) hm.le).trans ?_
  calc
    _ = ‖x‖ * ‖y‖ * (m * ‖K‖ + Real.sqrt (Fintype.card α) * (m * ‖K * Uᴴ * A‖)) := by ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (add_le_add (mass_contraction hm r) ?_) (by positivity)
      exact mul_le_of_le_one_right (by positivity) d

#print axioms PairObserver.charged_var
#print axioms PairObserver.uniform_var

end PairObserver
end
