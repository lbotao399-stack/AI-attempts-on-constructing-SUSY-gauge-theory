import ParityRank.Frame
import PairObserver.Eigen

/-! From a matrix inequality to the norm on every vector. -/
noncomputable section
namespace ParityRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset PairObserver
open scoped Matrix.L2OpNorm InnerProductSpace
variable {α ι : Type} [Fintype α] [Fintype ι]
open Module
variable [DecidableEq α] [DecidableEq ι]
variable {F G : Matrix α ι ℂ} {K E : Matrix ι ι ℂ}
  {r : ℕ} {τ s w e : ℝ}
open scoped ComplexOrder

omit [DecidableEq α] in
theorem gram_energy (A : Matrix α ι ℂ) (x : vec ι) :
    (⟪x,act (Aᴴ*A) x⟫_ℂ).re = ‖act A x‖^2 := by
  classical
  rw [compose]
  have e : ⟪act A x,act A x⟫_ℂ = ⟪x,act Aᴴ (act A x)⟫_ℂ := by
    unfold act
    rw [toEuclideanLin_conjTranspose_eq_adjoint,LinearMap.adjoint_inner_right]
  rw [← e,← cast_square,Complex.ofReal_re]

omit [DecidableEq α] in
theorem quadratic_pos (h : PosSemidef K) (x : vec ι) : 0 ≤ (⟪x,act K x⟫_ℂ).re := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
  exact h.re_dotProduct_nonneg (x : ι → ℂ)

omit [DecidableEq α] in
theorem weighted_energy (K : Matrix ι ι ℂ) (τ : ℝ) (x : vec ι) :
    (⟪x,act ((τ:ℂ) • K) x⟫_ℂ).re = τ * (⟪x,act K x⟫_ℂ).re := by
  rw [scaled_action,inner_smul_right,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]

omit [DecidableEq α] in
theorem gram_lower (p : PosSemidef (Fᴴ*F - ((τ^2:ℝ):ℂ) • (Kᴴ*K))) (x : vec ι) :
    τ * ‖act K x‖ ≤ ‖act F x‖ := by
  have e := quadratic_pos p x
  rw [act_diff,inner_sub_right,Complex.sub_re,weighted_energy,gram_energy,gram_energy] at e
  exact le_of_sq_le_sq (by rw [mul_pow]; exact sub_nonneg.mp e) (norm_nonneg _)

omit [DecidableEq α] in
theorem gram_upper (ht : 0 ≤ τ)
    (p : PosSemidef (((τ^2:ℝ):ℂ) • (1 : Matrix ι ι ℂ) - Fᴴ*F)) :
    ‖F‖ ≤ τ := by
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ ht
  intro x
  change ‖act F x‖ ≤ _
  have e := quadratic_pos p x
  rw [act_diff,inner_sub_right,Complex.sub_re,weighted_energy,unit_act,← cast_square,
    Complex.ofReal_re,gram_energy] at e
  exact le_of_sq_le_sq (by rw [mul_pow]; exact sub_nonneg.mp e) (by positivity)

#print axioms ParityRank.gram_energy
#print axioms ParityRank.quadratic_pos
#print axioms ParityRank.weighted_energy
#print axioms ParityRank.gram_lower
#print axioms ParityRank.gram_upper

end ParityRank
end
