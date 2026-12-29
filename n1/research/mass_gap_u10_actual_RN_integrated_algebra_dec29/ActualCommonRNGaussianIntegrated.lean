import XuGap.ActualCommonRNGaussianFourier
import Mathlib.MeasureTheory.Integral.Prod
noncomputable section
open Set MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace XuGap

theorem actualGaussianTimeWeight_integrable (n:ℕ):Integrable (actualGaussianTimeWeight n):=by
  unfold actualGaussianTimeWeight
  exact (integrable_cexp_neg_mul_sq (actualGaussianB_re n)).const_mul _

theorem actualGaussianTimeWeight_wave (n:ℕ) (p:FourMomentum):
    ∫ t:ℝ,actualGaussianTimeWeight n t * translationWave (t,0) p=actualEnergyGaussian n p:=by
  have he:∀ t:ℝ,translationWave (t,0) p=Complex.exp (Complex.I*(p.1:ℂ)*(t:ℂ)):=by
    intro t
    unfold translationWave timePhase
    simp only [inner_zero_left,add_zero,mul_one,Complex.ofReal_mul]
    congr 1
    ring
  simp_rw [he,actualGaussianTimeWeight_fourier]
  unfold actualEnergyGaussian
  rw [Complex.ofReal_pow,Complex.ofReal_exp,←Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (S:JointSpectrum H)

/-- Exact original Gaussian spectral read is the weak integrated time
translation on its actual diagonal matrix element. Fubini uses only
the original finite positive scalar spectral measure. -/
theorem actualGaussianIntegratedDiagonal (n:ℕ) (v:H):
    (∫ t:ℝ,actualGaussianTimeWeight n t*⟪v,S.U (t,0) v⟫_ℂ)=
      ⟪v,S.read (actualEnergyGaussian n) v⟫_ℂ:=by
  letI:=S.finite v
  rw [S.measure (actualEnergyGaussian_bounded n)]
  simp_rw [JointSpectrum.U,S.measure (translationWave_bounded _),←integral_const_mul]
  let f:=fun (t:ℝ) (p:FourMomentum)=>actualGaussianTimeWeight n t * translationWave (t,0) p
  have hInt:Integrable (Function.uncurry f) (volume.prod (S.μ v)):=by
    have hb:Integrable (fun z:ℝ×FourMomentum=>‖actualGaussianTimeWeight n z.1‖*(1:ℝ)) (volume.prod (S.μ v)):=
      (actualGaussianTimeWeight_integrable n).norm.mul_prod (integrable_const _)
    apply hb.mono'
    · apply Continuous.aestronglyMeasurable
      unfold f Function.uncurry actualGaussianTimeWeight translationWave timePhase
      fun_prop
    · exact Eventually.of_forall fun z=>by
        dsimp [f,Function.uncurry]
        rw [norm_mul,translationWave_norm]
  change (∫ t:ℝ,∫ p,f t p ∂S.μ v)=_
  rw [integral_integral_swap hInt]
  simp_rw [f,actualGaussianTimeWeight_wave]

#print axioms XuGap.actualGaussianTimeWeight_integrable
#print axioms XuGap.actualGaussianTimeWeight_wave
#print axioms XuGap.actualGaussianIntegratedDiagonal
end XuGap
