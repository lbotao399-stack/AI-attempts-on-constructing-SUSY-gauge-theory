import XuGap.MagneticCovariantFourier947
import XuGap.MagneticLandauUnwrappedMoments947
namespace XuGap.MagneticNeutralCircle947
noncomputable section
open MeasureTheory
open scoped ENNReal
open XuGap.MagneticCovariantFourier947 XuGap.MagneticLandauUnwrappedMoments947

def circleMean (f:UnitAddCircle→ℂ) : ℂ := ∫ y,f y ∂AddCircle.haarAddCircle

/-- True neutral unit-circle Poincaré inequality after subtracting the
actual constant Fourier projection. The derivative is the original
real periodic lift. No spectral gap is an input. -/
theorem neutral_circle_floor (f f':UnitAddCircle→ℂ) (hf:Continuous f) (hf':Continuous f')
    (hd:∀ y:ℝ,HasDerivAt (fun t:ℝ=>f (t:UnitAddCircle)) (f' (y:UnitAddCircle)) y) :
    (2*Real.pi)^2*(∫ y,‖f y-circleMean f‖^2 ∂AddCircle.haarAddCircle) ≤
      ∫ y,‖f' y‖^2 ∂AddCircle.haarAddCircle := by
  let v : C(UnitAddCircle,ℂ) := ⟨fun y=>f y-circleMean f,hf.sub continuous_const⟩
  let d : C(UnitAddCircle,ℂ) := ⟨f',hf'⟩
  have hvd (y:ℝ) : HasDerivAt (fun t:ℝ=>v (t:UnitAddCircle)) (d (y:UnitAddCircle)) y :=
    (hd y).sub_const _
  have hzero : fourierCoeff v 0=0 := by
    unfold fourierCoeff
    simp only [neg_zero,fourier_zero,one_smul]
    change (∫ y,f y-circleMean f ∂AddCircle.haarAddCircle)=0
    rw [integral_sub (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)) (integrable_const _)]
    unfold circleMean
    simp
  have hterm (k:ℤ) : ENNReal.ofReal ((2*Real.pi)^2)*ENNReal.ofReal (‖fourierCoeff v k‖^2)≤
      ENNReal.ofReal (‖fourierCoeff d k‖^2) := by
    by_cases hk:k=0
    · rw [hk,hzero,norm_zero,zero_pow (by norm_num),ENNReal.ofReal_zero,mul_zero]
      exact zero_le _
    · have h := magnetic_y_coeff v d d.continuous hvd k
      rw [h,norm_mul,norm_mul,norm_mul,norm_mul,Complex.norm_I,Complex.norm_intCast,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
      norm_num only [Complex.norm_ofNat, mul_one]
      have hk' : 1≤|(k:ℝ)| := by exact_mod_cast (Int.one_le_abs hk)
      rw [←ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have ha : (2*Real.pi)*‖fourierCoeff v k‖≤(2*Real.pi)*|(k:ℝ)| *‖fourierCoeff v k‖ := by
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hk') (norm_nonneg _)
      calc
        _ = ((2*Real.pi)*‖fourierCoeff v k‖)^2 := by ring
        _ ≤ _ := by gcongr
  have hs := ENNReal.tsum_le_tsum hterm
  rw [ENNReal.tsum_mul_left,magnetic_parseval_ENN,magnetic_parseval_ENN,←ENNReal.ofReal_mul (by positivity)] at hs
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg (fun y=>sq_nonneg ‖f' y‖))).mp hs

end
end XuGap.MagneticNeutralCircle947
#print axioms XuGap.MagneticNeutralCircle947.neutral_circle_floor
