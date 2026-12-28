import XuGap.ActualPointFormFromWeightedRead
import XuGap.ActualPhysicalPointUniformWeighted
import XuGap.CompactProduct
noncomputable section
open MeasureTheory Filter Topology Real
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (S:JointSpectrum H) (F:PointForm S.resolution.pieces) (f:SchwartzMap Momentum ℂ)
omit [CompleteSpace H] in
theorem actualShapeAverageRead_integrable (x:Momentum) (u v:S.resolution.smooth):
    Integrable (fun t:Momentum=>f t*F.read (x+t) u v):=by
  have hc:Continuous (fun t:Momentum=>x+t):=by fun_prop
  rw [show (fun t:Momentum=>f t*F.read (x+t) u v)=(fun t:Momentum=>F.read (x+t) u v*f t) from funext (fun t=>mul_comm _ _)]
  exact (f.integrable (μ:=volume)).bdd_mul' ((F.continuous u v).comp hc).aestronglyMeasurable
    (Eventually.of_forall fun t=>F.bound _ u v)
def actualShapeAverageRead (x:Momentum):
    S.resolution.smooth→ₗ⋆[ℂ]S.resolution.smooth→ₗ[ℂ]ℂ where
  toFun u:=
    { toFun:=fun v=>∫ t:Momentum,f t*F.read (x+t) u v
      map_add' v w:=by
        simp_rw [map_add,mul_add]
        rw [integral_add (actualShapeAverageRead_integrable S F f x u v) (actualShapeAverageRead_integrable S F f x u w)]
      map_smul' c v:=by
        simp_rw [map_smul,smul_eq_mul,mul_left_comm (f _) c]
        rw [integral_const_mul,RingHom.id_apply] }
  map_add' u v:=by
    ext w
    change (∫ t:Momentum,f t*F.read (x+t) (u+v) w)=
      (∫ t:Momentum,f t*F.read (x+t) u w)+(∫ t:Momentum,f t*F.read (x+t) v w)
    simp only [map_add,LinearMap.add_apply,mul_add]
    rw [integral_add (actualShapeAverageRead_integrable S F f x u w) (actualShapeAverageRead_integrable S F f x v w)]
  map_smul' c u:=by
    ext v
    change (∫ t:Momentum,f t*F.read (x+t) (c • u) v)=
      (starRingEnd ℂ c)*(∫ t:Momentum,f t*F.read (x+t) u v)
    simp only [map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul]
    simp_rw [mul_left_comm (f _) (starRingEnd ℂ c)]
    rw [integral_const_mul]
omit [CompleteSpace H] in
theorem actualShapeAverageRead_bound (x:Momentum) (u v:S.resolution.smooth):
    ‖actualShapeAverageRead S F f x u v‖≤
      (4*F.C*(∫ t:Momentum,‖f t‖))*S.resolution.pieces.p (F.m+2) u*S.resolution.pieces.p (F.m+2) v:=by
  let B:=4*F.C*S.resolution.pieces.p (F.m+2) u*S.resolution.pieces.p (F.m+2) v
  change ‖∫ t:Momentum,f t*F.read (x+t) u v‖≤_
  refine (norm_integral_le_of_norm_le ((f.integrable (μ:=volume)).norm.mul_const B) ?_).trans_eq ?_
  · filter_upwards with t
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (F.bound _ _ _) (norm_nonneg _)
  · rw [integral_mul_const];unfold B;ring
omit [CompleteSpace H] in
theorem actualShapeAverageRead_cont (u v:S.resolution.smooth):
    Continuous (fun x=>actualShapeAverageRead S F f x u v):=by
  apply continuous_iff_continuousAt.mpr
  intro x
  unfold actualShapeAverageRead
  let B:=4*F.C*S.resolution.pieces.p (F.m+2) u*S.resolution.pieces.p (F.m+2) v
  apply tendsto_integral_filter_of_dominated_convergence (fun t:Momentum=>‖f t‖*B)
  · exact Eventually.of_forall fun y=>(f.continuous.mul ((F.continuous u v).comp
      (by fun_prop:Continuous (fun t:Momentum=>y+t)))).aestronglyMeasurable
  · exact Eventually.of_forall fun y=>Eventually.of_forall fun t=>by rw [norm_mul];exact mul_le_mul_of_nonneg_left (F.bound _ _ _) (norm_nonneg _)
  · exact (f.integrable (μ:=volume)).norm.mul_const _
  · exact Eventually.of_forall fun t=>((F.continuous u v).comp
       (continuous_id.add continuous_const:Continuous (fun x:Momentum=>x+t))).tendsto x |>.const_mul (f t)
def actualShapeAveragePointForm:PointForm S.resolution.pieces:=
  actualPointForm_fromWeightedRead S (actualShapeAverageRead S F f) (actualShapeAverageRead_cont S F f)
    (by have:=F.nonneg;have:0≤∫ t:Momentum,‖f t‖:=integral_nonneg fun _=>norm_nonneg _;positivity)
    (actualShapeAverageRead_bound S F f)
#print axioms XuGap.actualShapeAverageRead_integrable
#print axioms XuGap.actualShapeAverageRead
#print axioms XuGap.actualShapeAverageRead_bound
#print axioms XuGap.actualShapeAverageRead_cont
#print axioms XuGap.actualShapeAveragePointForm
end XuGap
