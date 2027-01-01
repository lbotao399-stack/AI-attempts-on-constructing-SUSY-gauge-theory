import ReadingFit.Resolve
import ReadingFit.Smooth

/-! The common scalar denominator has a positive value for either choice of transfer multiplier. The graph matrix itself need not extend. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open Real
open scoped ContDiff
namespace ReadingFit

variable (M j : ℕ) [NeZero M] (θ : ℝ)

theorem low_zero : low 0 = 0 := by simp [low,omega_zero,k_zero]

theorem denom_ne (t : θ ≠ 0) : denom M j θ 0 ≠ 0 := by
  rw [denom_zero]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ t)

theorem smooth_scalar (t : θ ≠ 0) : ContDiffAt ℝ ∞ (scalar M j θ) 0 :=
  (smooth_low M).div (smooth_denom M j θ) (denom_ne M j θ t)

theorem smooth_vector (t : θ ≠ 0) (μ : Fin 4) :
    ContDiffAt ℝ ∞ (fun p => vector M j θ p μ) 0 :=
  (smooth_numerator M j θ μ).div (smooth_denom M j θ) (denom_ne M j θ t)

theorem scalar_zero : scalar M j θ 0 = 0 := by
  rw [scalar,scale_zero,low_zero,zero_div]

theorem vector_zero (μ : Fin 4) : vector M j θ 0 μ = 0 := by
  rw [vector,numerator_zero,zero_div]

theorem low_nonneg (p : Vector4) : 0 ≤ low p := by
  have a : 0 ≤ ∑ μ, (1 - cos (p μ)) :=
    Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (Real.cos_le_one _)
  unfold low kappa
  linarith [omega_ge p]

end ReadingFit

#print axioms ReadingFit.low_zero
#print axioms ReadingFit.denom_ne
#print axioms ReadingFit.smooth_scalar
#print axioms ReadingFit.smooth_vector
#print axioms ReadingFit.scalar_zero
#print axioms ReadingFit.vector_zero
#print axioms ReadingFit.low_nonneg
