import XuGap.ActualCenterContinuousMeasure
import Mathlib.MeasureTheory.Function.L2Space
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported InnerProductSpace
namespace XuGap
variable {H X:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
 (T:C(X,ℂ)→⋆ₐ[ℂ](H→L[ℂ]H))
theorem actualCenterRealReadSquare (v:H) (f:C_c(X,ℝ)):
    ‖T (actualCenterRealContinuous f) v‖^2=∫ q,(f q)^2 ∂actualCenterScalarMeasure T v:=by
  have hh:=actualCenterScalarMeasure_read T v (f*f)
  change (∫ q,f q*f q ∂actualCenterScalarMeasure T v)=_ at hh
  simp_rw [←pow_two] at hh
  rw [hh,actualCenterRealContinuous_mul,map_mul,ContinuousLinearMap.mul_apply]
  have hs:star (T (actualCenterRealContinuous f))=T (actualCenterRealContinuous f):=by rw [←map_star,actualCenterRealContinuous_star]
  rw [ContinuousLinearMap.star_eq_adjoint] at hs
  rw [←hs,ContinuousLinearMap.adjoint_inner_right,hs]
  exact (inner_self_eq_norm_sq (𝕜:=ℂ) _).symm
variable (μ:Measure X) [Measure.Regular μ]
omit [CompactSpace X] [T2Space X] in
theorem actualCenterRealMemLp (f:C_c(X,ℝ)):MemLp (⇑f) 2 μ:=
  f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport
def actualCenterRealToLp (f:C_c(X,ℝ)):Lp ℝ 2 μ:=
  (actualCenterRealMemLp μ f).toLp (⇑f)
omit [CompactSpace X] [T2Space X] in
theorem actualCenterRealToLp_sub (f g:C_c(X,ℝ)):
    actualCenterRealToLp μ (f-g)=actualCenterRealToLp μ f-actualCenterRealToLp μ g:=
  MemLp.toLp_sub (actualCenterRealMemLp μ f) (actualCenterRealMemLp μ g)
omit [CompactSpace X] [T2Space X] in
theorem actualCenterRealToLp_square (f:C_c(X,ℝ)):
    ‖actualCenterRealToLp μ f‖^2=∫ q,(f q)^2 ∂μ:=by
  let g:=actualCenterRealToLp μ f
  have h:=congrArg RCLike.re (L2.inner_def (𝕜:=ℝ) g g)
  rw [←integral_re (L2.integrable_inner _ _),inner_self_eq_norm_sq] at h
  change ‖g‖^2=∫ q,(f q)^2 ∂μ
  rw [h]
  apply integral_congr_ae
  have hg:=MemLp.coeFn_toLp (actualCenterRealMemLp μ f)
  filter_upwards [hg] with q hq
  change RCLike.re ⟪g q,g q⟫_ℝ=(f q)^2
  rw [inner_self_eq_norm_sq]
  change g q=f q at hq
  rw [hq,Real.norm_eq_abs,sq_abs]
theorem actualCenterRealReadNorm (v:H) (f:C_c(X,ℝ)):
    ‖T (actualCenterRealContinuous f) v‖=
      (eLpNorm (⇑f) 2 (actualCenterScalarMeasure T v)).toReal:=by
  let ν:=actualCenterScalarMeasure T v
  letI:Measure.Regular ν:=by dsimp [ν,actualCenterScalarMeasure,RealRMK.rieszMeasure];infer_instance
  have h:‖actualCenterRealToLp ν f‖=(eLpNorm (⇑f) 2 ν).toReal:=by
    unfold actualCenterRealToLp
    rw [Lp.norm_toLp]
  rw [←h]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [actualCenterRealReadSquare T,actualCenterRealToLp_square ν]
#print axioms XuGap.actualCenterRealReadSquare
#print axioms XuGap.actualCenterRealToLp_square
#print axioms XuGap.actualCenterRealReadNorm
end XuGap
