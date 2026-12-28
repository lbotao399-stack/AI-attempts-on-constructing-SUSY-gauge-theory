import XuGap.MagneticNeutralPhysicalFloor947
namespace XuGap.MagneticNeutralKernel947
noncomputable section
open MeasureTheory
open scoped ENNReal InnerProductSpace
open XuGap.MagneticNeutralPhysicalFloor947 XuGap.MagneticNeutralRectangle947
open XuGap.MagneticSpin947 XuGap.MagneticMixedDerivatives947 XuGap.MagneticDiracAnticommutator947
open XuGap.MagneticCoverDescent947 XuGap.MagneticMeasureBounds947 XuGap.MagneticLandauNormIdentity947

abbrev H := Lp Spin 2 (magMeasure.prod magMeasure)

def constantEmbedding : Spin →ₗ[ℂ] H := by
  letI := rectangle_probability
  exact Lp.constₗ 2 (magMeasure.prod magMeasure) ℂ

theorem constantEmbedding_norm (v:Spin) : ‖constantEmbedding v‖=‖v‖ := by
  letI := rectangle_probability
  change ‖Lp.const 2 (magMeasure.prod magMeasure) v‖=_
  rw [Lp.norm_const _ _ _ (by norm_num)]
  simp

theorem constantEmbedding_injective : Function.Injective constantEmbedding := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  apply norm_eq_zero.mp
  rw [←constantEmbedding_norm,hx,norm_zero]

theorem neutral_constant_rank : Module.finrank ℂ (LinearMap.range constantEmbedding)=4 := by
  rw [LinearMap.finrank_range_of_inj constantEmbedding_injective]
  simp [Spin]

/-- A smooth physical neutral null vector lies in the genuine
four-dimensional constant subspace in Haar L². No weak-domain
regularity is asserted here. -/
theorem neutral_smooth_null_ae (u:MagCoord→Spin) (hu:ContDiff ℝ 2 u)
    (hs:∀ k x,u (x+e k)=u x)
    (hz:∀ z,descend (D 0 0 0 1 u) z+descend (D 0 0 2 3 u) z=0) :
    descend u=ᵐ[magMeasure.prod magMeasure] (fun _=>neutralConstant u) := by
  letI := rectangle_probability
  have h := neutral_physical_floor u hu hs
  simp_rw [hz,norm_zero,zero_pow (by norm_num:2≠0),integral_zero] at h
  have hi : Integrable (fun z=>‖descend u z-neutralConstant u‖^2) (magMeasure.prod magMeasure) :=
    (continuous_product_memLp 2 _ ((descend_continuous u hu.continuous (hs 1) (hs 3)).sub continuous_const)).integrable_norm_pow (by norm_num)
  have hn : 0≤∫ z,‖descend u z-neutralConstant u‖^2 ∂(magMeasure.prod magMeasure) := integral_nonneg (fun _=>sq_nonneg _)
  have hg : 0<(2*Real.pi)^2:=by positivity
  have h0 : (∫ z,‖descend u z-neutralConstant u‖^2 ∂(magMeasure.prod magMeasure))=0 :=
    le_antisymm (nonpos_of_mul_nonpos_right h hg) hn
  have hae := (integral_eq_zero_iff_of_nonneg (fun _=>sq_nonneg _) hi).mp h0
  filter_upwards [hae] with z h
  change ‖descend u z-neutralConstant u‖^2=0 at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero h))

end
end XuGap.MagneticNeutralKernel947
#print axioms XuGap.MagneticNeutralKernel947.constantEmbedding_norm
#print axioms XuGap.MagneticNeutralKernel947.constantEmbedding_injective
#print axioms XuGap.MagneticNeutralKernel947.neutral_constant_rank
#print axioms XuGap.MagneticNeutralKernel947.neutral_smooth_null_ae
