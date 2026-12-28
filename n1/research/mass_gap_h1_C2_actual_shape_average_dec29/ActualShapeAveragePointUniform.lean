import XuGap.ActualShapeAveragePointForm
import XuGap.ActualCenterPointTransport
noncomputable section
open MeasureTheory Filter Topology Real
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (F:PointForm S.resolution.pieces) (f:SchwartzMap Momentum ℂ)
 (hT:∀ x y u v,F.read (x+y) (S.translate y u) (S.translate y v)=F.read x u v)
include hT in
theorem actualShapeAveragePoint_integral {e:ℝ} (he:0≤e) (x:Momentum):
    physicalPoint (actualShapeAveragePointForm S F f) e x=
      ∫ t:Momentum,f t • physicalPoint F e (x+t):=by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  have hI:Integrable (fun t:Momentum=>f t • physicalPoint F e (x+t)):=smear_integrable volume f ((actualCenterPoint_cont F hT he).comp
    (by fun_prop:Continuous (fun t:Momentum=>x+t))) (fun t=>physicalPoint_bound F he _)
  have hiv:Integrable (fun t:Momentum=>(f t • physicalPoint F e (x+t)) v):=
    (ContinuousLinearMap.apply ℂ H v).integrable_comp hI
  rw [ContinuousLinearMap.integral_apply hI,←integral_inner hiv,physicalPoint_element]
  change (∫ t:Momentum,f t*F.read (x+t) ((S.input e).includeBand u) ((S.input e).includeBand v))=_
  apply integral_congr_ae
  filter_upwards with t
  rw [ContinuousLinearMap.smul_apply,inner_smul_right,physicalPoint_element]
include hT in
theorem actualShapeAveragePoint_translate (x y:Momentum) (u v:S.resolution.smooth):
    (actualShapeAveragePointForm S F f).read (x+y) (S.translate y u) (S.translate y v)=
      (actualShapeAveragePointForm S F f).read x u v:=by
  change (∫ t:Momentum,f t*F.read (x+y+t) (S.translate y u) (S.translate y v))=_
  change _=(∫ t:Momentum,f t*F.read (x+t) u v)
  apply integral_congr_ae
  filter_upwards with t
  rw [show x+y+t=x+t+y by abel,hT]
variable {K:ℝ} {d:ℕ} (hK:0≤K)
 (hPoly:∀ e:ℝ,0≤e→∀ x:Momentum,‖physicalPoint F e x‖≤K*(1+e)^d)
 (hf:∫ t:Momentum,‖f t‖≤1)
include hT hK hPoly hf in
theorem actualShapeAveragePoint_uniform {e:ℝ} (he:0≤e) (x:Momentum):
    ‖physicalPoint (actualShapeAveragePointForm S F f) e x‖≤K*(1+e)^d:=by
  rw [actualShapeAveragePoint_integral F f hT he]
  refine (norm_integral_le_of_norm_le ((f.integrable (μ:=volume)).norm.mul_const (K*(1+e)^d)) ?_).trans ?_
  · filter_upwards with t
    change ‖f t • physicalPoint F e (x+t)‖≤‖f t‖*(K*(1+e)^d)
    exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (hPoly e he _) (norm_nonneg _))
  · rw [integral_mul_const]
    exact mul_le_of_le_one_left (by positivity) hf
#print axioms XuGap.actualShapeAveragePoint_integral
#print axioms XuGap.actualShapeAveragePoint_translate
#print axioms XuGap.actualShapeAveragePoint_uniform
end XuGap
