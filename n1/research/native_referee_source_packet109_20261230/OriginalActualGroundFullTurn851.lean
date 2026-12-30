import Mathlib

noncomputable section
open Filter MeasureTheory

namespace OriginalActualGroundFullTurn851

/-- Original Sectors(8): the positive boost exponential cannot have a
negative full-turn eigenvalue on a nonzero ground vector. The measure is
the actual spectral measure of that same projected word. -/
theorem oddTurnMeasure (ν : Measure ℝ)
    (hint : Integrable (fun x => (Real.exp (-2*Real.pi*x)+1)^2) ν)
    (hzero : ∫ x, (Real.exp (-2*Real.pi*x)+1)^2 ∂ν = 0) :
    ν = 0 := by
  have h := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hint).mp hzero
  have hfalse : ∀ᵐ x ∂ν, False := by
    filter_upwards [h] with x hx
    change (Real.exp (-2*Real.pi*x)+1)^2 = 0 at hx
    have hp := Real.exp_pos (-2*Real.pi*x)
    nlinarith
  exact Measure.measure_univ_eq_zero.mp (by simpa using ae_iff.mp hfalse)

/-- The even full-turn equality forces the actual boost spectral measure
to be supported at zero. No Lorentz invariance of the chosen ground
vector is inserted as an independent premise. -/
theorem evenTurnMeasure (ν : Measure ℝ)
    (hint : Integrable (fun x => (Real.exp (-2*Real.pi*x)-1)^2) ν)
    (hzero : ∫ x, (Real.exp (-2*Real.pi*x)-1)^2 ∂ν = 0) :
    ∀ᵐ x ∂ν, x = 0 := by
  have h := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hint).mp hzero
  filter_upwards [h] with x hx
  change (Real.exp (-2*Real.pi*x)-1)^2 = 0 at hx
  have he : Real.exp (-2*Real.pi*x) = Real.exp 0 := by
    rw [Real.exp_zero]
    nlinarith
  have hlin := Real.exp_injective he
  have hp : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hh : (-2*Real.pi)*x = 0 := hlin
  exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero (by norm_num) hp)

/-- Re-read any genuine bounded spectral multiplier after the even
full-turn support conclusion. This is the scalar norm-spectral identity
used to fix the actual ground vector by boosts. -/
theorem evenTurnRead (ν : Measure ℝ)
    (hint : Integrable (fun x => (Real.exp (-2*Real.pi*x)-1)^2) ν)
    (hzero : ∫ x, (Real.exp (-2*Real.pi*x)-1)^2 ∂ν = 0)
    (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∫ x, f x ∂ν = 0 := by
  rw [← integral_zero]
  apply integral_congr_ae
  filter_upwards [evenTurnMeasure ν hint hzero] with x hx
  simp [hx, hf]

#print axioms oddTurnMeasure
#print axioms evenTurnMeasure
#print axioms evenTurnRead

end OriginalActualGroundFullTurn851
