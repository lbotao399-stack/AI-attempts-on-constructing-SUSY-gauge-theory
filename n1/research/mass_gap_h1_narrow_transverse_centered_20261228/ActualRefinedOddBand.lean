import XuGap.ActualUncutOddBand
import XuGap.OddBox
noncomputable section
open MeasureTheory Real Filter Topology
open scoped InnerProductSpace ComplexConjugate SchwartzMap
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {R M N K:ℝ}
theorem OddBand.spatial_refined (a:OddBand H R M N) (hK:0≤K)
    (hanti:∀ x y v,‖⟪a.A x v,a.A y v⟫_ℂ+⟪a.B y v,a.B x v⟫_ℂ‖≤K*‖v‖^2)
    {f:Spatial→ℂ} (hc:Continuous f) (hf:Integrable f) (hf2:Integrable (fun x=>‖f x‖^2)) (v:H):
    ‖∫ x,f x • a.A x v‖^2≤K*‖v‖^2*(volume.real (Metric.closedBall (0:Spatial) R)*∫ x,‖f x‖^2):=
  odd_spatial_sq (A:=fun x=>a.A x v) (B:=fun x=>a.B x v)
    (by positivity) (fun x y h=>a.locality x y h v) (fun x y=>hanti x y v)
    hc hf2 (spatial_smear_integrable hf (a.contA v) (M:=M*‖v‖) fun x=>
      ((a.A x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (a.boundA x) (norm_nonneg v)))
    (a.contA v) (spatial_smear_integrable (spatial_smear_conj hf hc) (a.contB v)
      (M:=N*‖v‖) fun x=>((a.B x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (a.boundB x) (norm_nonneg v)))
    (a.contB v)

def oddRefinedConstant (R K:ℝ) (g:𝓢(Spatial,ℂ)) : ℝ :=
  √(K*(volume.real (Metric.closedBall (0:Spatial) R)*∫ x,‖g x‖^2))

theorem OddBand.box_refined (a:OddBand H R M N) (hK:0≤K)
    (hanti:∀ x y v,‖⟪a.A x v,a.A y v⟫_ℂ+⟪a.B y v,a.B x v⟫_ℂ‖≤K*‖v‖^2)
    (g:𝓢(Spatial,ℂ)) {b:Fin 3→ℝ} (hb:∀ i,0<b i) (p:Spatial) (v:H):
    ‖∫ x,boxKernel g b p x • a.A x v‖≤oddRefinedConstant R K g*√(b 0*b 1*b 2)*‖v‖:=by
  obtain ⟨hi,hi2⟩:=boxKernel_integrable g hb p
  have h:=a.spatial_refined hK hanti (boxKernel_cont _ _ _) hi hi2 v
  rw [boxKernel_square g hb p] at h
  have hv:0≤volume.real (Metric.closedBall (0:Spatial) R):=ENNReal.toReal_nonneg
  have hg:0≤∫ x,‖g x‖^2:=integral_nonneg fun _=>sq_nonneg _
  unfold oddRefinedConstant
  refine le_of_sq_le_sq (h.trans_eq ?_) (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (mul_pos (mul_pos (hb 0) (hb 1)) (hb 2)).le]
  ring_nf

theorem actualProjectedOdd_box_refined (a:OddBand H R M N) (hK:0≤K)
    (hanti:∀ x y v,‖⟪a.A x v,a.A y v⟫_ℂ+⟪a.B y v,a.B x v⟫_ℂ‖≤K*‖v‖^2)
    (P:H→L[ℂ] H) (hp:‖P‖≤1) (hcont:Continuous (fun y=>P*a.A y))
    {b:Fin 3→ℝ} (hb:∀ i,0<b i):
    ‖∫ y,boxKernel spatialKernel b 0 y • (P*a.A y)‖≤
      oddRefinedConstant R K spatialKernel*√(b 0*b 1*b 2):=by
  have h:=boxKernel_integrable spatialKernel hb 0
  have hbound (y:Spatial):‖P*a.A y‖≤M:=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hp).trans (a.boundA _))
  have hi:=spatial_smear_integrable h.1 hcont hbound
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
  intro v
  have hv:=spatial_smear_integrable h.1 (a.contA v) (M:=M*‖v‖)
    (fun y=>(a.A y).le_of_opNorm_le (a.boundA y) v)
  have hbox:=a.box_refined hK hanti spatialKernel hb 0 v
  have eq:(∫ y,boxKernel spatialKernel b 0 y • (P*a.A y)) v=
    P (∫ y,boxKernel spatialKernel b 0 y • a.A y v):=by
    rw [ContinuousLinearMap.integral_apply hi,←P.integral_comp_comm hv]
    apply integral_congr_ae
    filter_upwards with y
    rw [map_smul]
    rfl
  rw [eq]
  exact ((P.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hp)).trans hbox

#print axioms XuGap.OddBand.spatial_refined
#print axioms XuGap.OddBand.box_refined
#print axioms XuGap.actualProjectedOdd_box_refined
end XuGap
