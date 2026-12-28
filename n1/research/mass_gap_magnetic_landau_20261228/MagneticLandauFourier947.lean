import Mathlib

namespace XuGap.MagneticLandauFourier947
open MeasureTheory Set
open scoped Interval

noncomputable section

/-- The actual unit y-circle coefficient. The magnetic seam multiplies
by the m-th ordinary Fourier character. -/
def magneticCoeff (u : ℝ → UnitAddCircle → ℂ) (k : ℤ) (x : ℝ) : ℂ :=
  fourierCoeff (u x) k

theorem magnetic_fourier_transition (u : ℝ → UnitAddCircle → ℂ) (m : ℤ)
    (h : ∀ x y, u (x+1) y = fourier m y*u x y) (k : ℤ) (x : ℝ) :
    magneticCoeff u k (x+1) = magneticCoeff u (k-m) x := by
  unfold magneticCoeff fourierCoeff
  apply integral_congr_ae
  exact ae_of_all _ (fun y => by
    change fourier (-k) y * u (x+1) y = fourier (-(k-m)) y * u x y
    rw [h,←mul_assoc,←fourier_add]
    have he : -k+m = -(k-m) := by ring
    rw [he])

/-- Literal Fourier coefficient derivative on the unit y-period with the
original periodic fiber at fixed x: ∂_y gives 2π i k. The zero mode uses
the exact FTC at the two equal endpoints. -/
theorem unit_fourier_derivative (f f' : ℝ → ℂ)
    (hf : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt f (f' x) x)
    (hfi : IntervalIntegrable f' volume 0 1) (hp : f 1 = f 0)
    (k : ℤ) :
    fourierCoeffOn (by norm_num : (0:ℝ)<1) f' k =
      (2*(Real.pi:ℂ)*Complex.I*(k:ℂ)) *
      fourierCoeffOn (by norm_num : (0:ℝ)<1) f k := by
  by_cases hk : k = 0
  · subst k
    rw [fourierCoeffOn_eq_integral]
    simp only [sub_zero,one_div,inv_one,one_smul,neg_zero,fourier_zero,
      Int.cast_zero,mul_zero]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hf hfi,hp,sub_self,zero_mul]
  · have hh := fourierCoeffOn_of_hasDerivAt (by norm_num : (0:ℝ)<1) hk hf hfi
    simp only [hp,sub_self,mul_zero,Complex.ofReal_one,Complex.ofReal_zero,
      sub_zero,one_mul,zero_sub] at hh
    have hC : (-2*(Real.pi:ℂ)*Complex.I*(k:ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
        (by exact_mod_cast hk)
    field_simp at hh
    have hC' : (2*(Real.pi:ℂ)*Complex.I*(k:ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
        (by exact_mod_cast hk)
    have he := (eq_div_iff hC').mp hh
    simpa [mul_comm] using he.symm


/-- Actual ordinary Fourier Parseval for smooth/continuous y-fibers,
in the normalized unit Haar measure used by the magnetic Fourier
coefficient. This supplies the precise Parseval input to residue
unwrapping, not a different period or weight. -/
theorem unit_fourier_parseval (f : C(UnitAddCircle, ℂ)) :
    (∑' k : ℤ, ‖fourierCoeff f k‖^2) =
      ∫ y : UnitAddCircle, ‖f y‖^2 ∂AddCircle.haarAddCircle := by
  have hh := tsum_sq_fourierCoeff
    (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ f)
  simp_rw [fourierCoeff_toLp] at hh
  rw [hh]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toAEEqFun AddCircle.haarAddCircle f] with y hy
  change ‖(ContinuousMap.toAEEqFun AddCircle.haarAddCircle f) y‖^2 = ‖f y‖^2
  rw [hy]

end
end XuGap.MagneticLandauFourier947

#print axioms XuGap.MagneticLandauFourier947.magnetic_fourier_transition
#print axioms XuGap.MagneticLandauFourier947.unit_fourier_derivative

#print axioms XuGap.MagneticLandauFourier947.unit_fourier_parseval
