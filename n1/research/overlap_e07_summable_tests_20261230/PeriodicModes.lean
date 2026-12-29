import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Translated Fourier modes on the periodic test box

The frequency norm is the integer max norm. The character uses the
positive sign, and the coefficient below uses the negative character.
-/
noncomputable section
open UnitAddTorus MeasureTheory Finset
namespace E07.Review
variable {p : ℕ}

def axis (j : Fin p) (t : ℝ) : UnitAddTorus (Fin p) :=
  Pi.single j (t : UnitAddCircle)

def waveNumber (k : ℤ) : ℂ := 2 * Real.pi * Complex.I * k

theorem torus_probability (p : ℕ) :
    (volume : Measure (UnitAddTorus (Fin p))).real Set.univ = 1 := by
  change (volume : Measure (Fin p → UnitAddCircle)).real Set.univ = 1
  rw [measureReal_def, volume_pi, Measure.pi_univ]
  simp [AddCircle.measure_univ]

theorem mode_translation (v : Fin p → ℤ) (x y : UnitAddTorus (Fin p)) :
    mFourier v (x + y) = mFourier v x * mFourier v y := by
  change (∏ i, fourier (v i) (x i + y i)) =
    (∏ i, fourier (v i) (x i)) * (∏ i, fourier (v i) (y i))
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

theorem mode_axis (v : Fin p → ℤ) (j : Fin p) (t : ℝ) :
    mFourier v (axis j t) = Complex.exp (waveNumber (v j) * t) := by
  change (∏ i, fourier (v i) (axis j t i)) = _
  rw [prod_eq_single j]
  · simp [axis, fourier_coe_apply, waveNumber]
  · intro i _ hi
    simp [axis, Pi.single_eq_of_ne hi, fourier_eval_zero]
  · simp

theorem mode_translated_deriv (v : Fin p → ℤ) (j : Fin p)
    (x : UnitAddTorus (Fin p)) (t : ℝ) :
    HasDerivAt (fun s : ℝ => mFourier v (x + axis j s))
      (waveNumber (v j) * mFourier v (x + axis j t)) t := by
  simp only [mode_translation, mode_axis]
  have d := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
    (waveNumber (v j))).cexp.const_mul (mFourier v x)
  convert d using 1
  simp
  ring

theorem mode_value_le (v : Fin p → ℤ) (x : UnitAddTorus (Fin p)) :
    ‖mFourier v x‖ ≤ 1 :=
  ((mFourier v).norm_coe_le_norm x).trans_eq mFourier_norm

theorem coefficient_integral (f : C(UnitAddTorus (Fin p), ℂ)) (v : Fin p → ℤ) :
    mFourierCoeff f v = ∫ x, mFourier (-v) x * f x := by
  have eq : (volume : Measure UnitAddCircle) = @volume UnitAddCircle instMeasureSpaceUnitAddCircle := by
    change (volume : Measure (AddCircle (1 : ℝ))) = AddCircle.haarAddCircle
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    simp
  rw [volume_pi, eq]
  rfl

theorem coefficient_le (f : C(UnitAddTorus (Fin p), ℂ)) (v : Fin p → ℤ) :
    ‖mFourierCoeff f v‖ ≤ ‖f‖ := by
  rw [coefficient_integral]
  refine (norm_integral_le_of_norm_le_const (C := ‖f‖) (Filter.Eventually.of_forall
    fun x => ?_)).trans ?_
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (mode_value_le _ _)).trans
      (f.norm_coe_le_norm x)
  · rw [torus_probability, mul_one]

theorem shifted_coefficient (f : C(UnitAddTorus (Fin p), ℂ)) (v : Fin p → ℤ)
    (y : UnitAddTorus (Fin p)) :
    (∫ x, mFourier (-v) x * f (x + y)) = mFourier v y * mFourierCoeff f v := by
  rw [coefficient_integral]
  rw [← integral_add_right_eq_self (fun x => mFourier (-v) x * f x) y, ← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  have h : mFourier v y * mFourier (-v) y = 1 := by
    rw [← mFourier_add, add_neg_cancel, mFourier_zero]
    rfl
  change mFourier (-v) x * f (x + y) = mFourier v y * (mFourier (-v) (x + y) * f (x + y))
  rw [mode_translation, ← mul_assoc, mul_left_comm (mFourier v y) (mFourier (-v) x), h, mul_one]

#print axioms E07.Review.axis
#print axioms E07.Review.waveNumber
#print axioms E07.Review.torus_probability
#print axioms E07.Review.mode_translation
#print axioms E07.Review.mode_axis
#print axioms E07.Review.mode_translated_deriv
#print axioms E07.Review.mode_value_le
#print axioms E07.Review.coefficient_integral
#print axioms E07.Review.coefficient_le
#print axioms E07.Review.shifted_coefficient
end E07.Review
