import ReadingFit.Axis
import ReadingFit.Ratio

/-! The whole nonprincipal sum disappears from the first derivative. The scalar part has a minimum before division. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open Real
open scoped ContDiff
namespace ReadingFit

theorem low_has (M : ℕ) (μ : Fin 4) :
    HasDerivAt (fun t => low (scale M (axis μ t))) 0 0 := by
  have h : IsLocalMin (fun t => low (scale M (axis μ t))) 0 :=
    Eventually.of_forall fun t => by
      simp only [axis_zero,scale_zero,low_zero]
      exact low_nonneg _
  have b := at_axis (smooth_low M) μ
  rw [h.hasDerivAt_eq_zero b] at b
  exact b

variable (M j : ℕ) [NeZero M] (θ : ℝ)

theorem numerator_has (μ ν : Fin 4) :
    HasDerivAt (fun t => numerator M j θ (axis μ t) ν)
      (θ * ((if ν = μ then 1 else 0) / M)) 0 := by
  have h := ((low_has M μ).mul (at_axis (smooth_rest M j θ ν) μ)).add
      ((at_axis (smooth_factor M j θ) μ).mul (wave_has M μ ν))
  simp only [axis_zero,scale_zero,low_zero,factor_zero,zero_mul,add_zero,zero_add,
    show wave 0 ν = 0 by simp [wave],mul_zero] at h
  exact h

theorem scalar_has (e : θ ≠ 0) (μ : Fin 4) :
    HasDerivAt (fun t => scalar M j θ (axis μ t)) 0 0 := by
  have n : denom M j θ (axis μ 0) ≠ 0 := by rw [axis_zero]; exact denom_ne M j θ e
  have h := (low_has M μ).div (at_axis (smooth_denom M j θ) μ) n
  simp only [axis_zero,scale_zero,low_zero,zero_mul,sub_zero,zero_div] at h
  exact h

theorem vector_has (e : θ ≠ 0) (μ ν : Fin 4) :
    HasDerivAt (fun t => vector M j θ (axis μ t) ν)
      (if ν = μ then 1/(2*(M:ℝ)*θ) else 0) 0 := by
  have n : denom M j θ (axis μ 0) ≠ 0 := by rw [axis_zero]; exact denom_ne M j θ e
  have h := (numerator_has M j θ μ ν).div (at_axis (smooth_denom M j θ) μ) n
  simp only [axis_zero,numerator_zero,zero_mul,sub_zero,denom_zero] at h
  have m : (M:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  convert h using 1
  split
  · field_simp
    ring
  · simp

end ReadingFit

#print axioms ReadingFit.low_has
#print axioms ReadingFit.numerator_has
#print axioms ReadingFit.scalar_has
#print axioms ReadingFit.vector_has
