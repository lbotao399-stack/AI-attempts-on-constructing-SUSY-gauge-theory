import ThermalWords.CircleSum

/-! A uniform absolute coefficient budget and a bound on every band of discarded frequencies. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1SignScalarU01
open Finset HasAntidiagonal
open scoped ComplexConjugate
variable {z : ℂ} {q : ℝ} {d i j : ℕ}

theorem coeff_total (d : ℕ) :
    ∑ i ∈ range (d+1), |radicalCoeff i| = 2 - signCoeff d := by
  have a (i : ℕ) : |radicalCoeff i| = (if i = 0 then (1:ℝ) else 0) + nonconstant i := by
    by_cases e : i = 0
    · simp [e,nonconstant,radicalCoeff,diffSeq,delay,signCoeff]
    · simp [nonconstant,e]
  simp_rw [a,sum_add_distrib,mass_telescopes]
  simp
  ring

theorem weight_eq (i j : ℕ) :
    |weightMode i * weightMode j| = |radicalCoeff i| * |radicalCoeff j| * radius^(i+j) := by
  rw [weightMode,weightMode,abs_mul,abs_mul,abs_mul,abs_pow,abs_pow,
    abs_of_nonneg (by norm_num [radius] : 0 ≤ radius),pow_add]
  ring

theorem weight_bound (i j : ℕ) (h : d ≤ i+j) :
    |weightMode i * weightMode j| ≤ |radicalCoeff i| * |radicalCoeff j| * radius^d := by
  rw [weight_eq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num [radius])
    (by norm_num [radius]) h) (by positivity)

theorem weighted_bound {f : ℕ → ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (d : ℕ)
    (h : ∀ i j, |f i j| ≤ |radicalCoeff i| * |radicalCoeff j| * B) :
    |∑ i ∈ range (d+1), ∑ j ∈ range (d+1), f i j| ≤ 4 * B := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => h i j)).trans ?_)
  simp only [← sum_mul,← mul_sum,coeff_total]
  exact mul_le_mul_of_nonneg_right (by nlinarith [c_le d,c_nn d]) hB

#print axioms ThermalWords.coeff_total
#print axioms ThermalWords.weight_eq
#print axioms ThermalWords.weight_bound
#print axioms ThermalWords.weighted_bound

end ThermalWords
end
