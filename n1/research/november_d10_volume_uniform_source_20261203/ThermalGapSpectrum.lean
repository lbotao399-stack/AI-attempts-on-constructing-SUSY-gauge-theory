import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ThermalGapSpectrum

theorem wrap_reserve (P s : ℝ) (h : s < P) :
    0 < (P-s)/2 ∧ 0 < P-(s+(P-s)/2) := by
  constructor <;> linarith

theorem reference_energy_three (P x y E₁ E₂ E₃ : ℝ) :
    Real.exp (-x*E₁) * Real.exp (-y*E₂) * Real.exp (-(P-x-y)*E₃) =
    Real.exp (-P*E₃) * Real.exp (-x*(E₁-E₃)) * Real.exp (-y*(E₂-E₃)) := by
  simp only [← Real.exp_add]
  congr 1
  ring

theorem frequency_shift (x t ω : ℝ) :
    Real.exp (-x*ω) = Real.exp (t*ω) * Real.exp (-(x+t)*ω) := by
  rw [← Real.exp_add]
  congr 1
  ring

theorem negative_shift_price (t ε ω : ℝ) (ht : 0≤t) (hω : ω≤ -ε) :
    Real.exp (t*ω) ≤ Real.exp (-t*ε) := by
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left hω ht
  linarith

theorem scalar_spectral_bound (a b B t ε ω : ℝ) (hB : 0≤B)
    (ht : 0≤t) (hω : ω≤ -ε) (hb : |b|≤B)
    (h : a=Real.exp (t*ω)*b) : |a| ≤ Real.exp (-t*ε)*B := by
  rw [h, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (t*ω)*|b| ≤ Real.exp (t*ω)*B :=
      mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ ≤ Real.exp (-t*ε)*B :=
      mul_le_mul_of_nonneg_right (negative_shift_price t ε ω ht hω) hB

theorem two_gap_shift (x y u v a b : ℝ) :
    Real.exp (-(x*a+y*b)) =
      Real.exp ((u-x)*a+(v-y)*b) * Real.exp (-(u*a+v*b)) := by
  rw [← Real.exp_add]
  congr 1
  ring

#print axioms wrap_reserve
#print axioms reference_energy_three
#print axioms frequency_shift
#print axioms negative_shift_price
#print axioms scalar_spectral_bound
#print axioms two_gap_shift
end ThermalGapSpectrum
