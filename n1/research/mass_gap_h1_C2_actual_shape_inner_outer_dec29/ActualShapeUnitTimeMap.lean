import XuGap.ActualShapeAveragePointUniform
import XuGap.ActualUnitTimeMap
import XuGap.ActualUnitTimeLinear
import XuGap.ActualShapeSmoothApprox
noncomputable section
open MeasureTheory Filter Topology Real
open scoped SchwartzMap InnerProductSpace
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (F:PointForm S.resolution.pieces)
 (hT:∀ x y u v,F.read (x+y) (S.translate y u) (S.translate y v)=F.read x u v)
 (f:TimeTest) (y:Spatial)
include hT in
theorem actualShiftUnitTimeMap_matrix (x:Momentum) (u v:S.resolution.smooth):
    ⟪(u:H),(S.shiftCore x (actualUnitTimeMap F y f) v:H)⟫_ℂ=
      ∫ t:ℝ,f t*F.read (t • axis 0+spaceVector y+x) u v:=by
  change ⟪(u:H),S.move x (actualUnitTimeMap F y f (S.translate (-x) v))⟫_ℂ=_
  rw [←show S.move (-(-x))=S.move x by rw [neg_neg],←S.move_inner]
  change ⟪(S.translate (-x) u:H),(actualUnitTimeMap F y f (S.translate (-x) v):H)⟫_ℂ=_
  rw [actualUnitTimeMap_matrix F hT]
  apply integral_congr_ae
  filter_upwards with t
  rw [←hT (t • axis 0+spaceVector y+x) (-x) u v,add_neg_cancel_right]
variable (g:SchwartzMap Momentum ℂ)
include hT in
theorem actualShapeUnitTimeMap_matrix (u v:S.resolution.smooth):
    ⟪(u:H),(actualUnitTimeMap (actualShapeAveragePointForm S F g) y f v:H)⟫_ℂ=
      ∫ x:Momentum,g x*⟪(u:H),(S.shiftCore x (actualUnitTimeMap F y f) v:H)⟫_ℂ:=by
  rw [actualUnitTimeMap_matrix _ (actualShapeAveragePoint_translate F g hT)]
  let M:=4*F.C*S.resolution.pieces.p (F.m+2) u*S.resolution.pieces.p (F.m+2) v
  let G (t:ℝ) (x:Momentum):=f t*(g x*F.read (t • axis 0+spaceVector y+x) u v)
  have hI:Integrable (Function.uncurry G) (volume.prod volume):=by
    have hM:Integrable (fun z:ℝ×Momentum=>‖f z.1‖*‖g z.2‖*M) (volume.prod volume):=
      (f.integrable.norm.mul_prod g.integrable.norm).mul_const M
    have hc:Continuous (Function.uncurry G):=(f.continuous.comp continuous_fst).mul
      ((g.continuous.comp continuous_snd).mul ((F.continuous u v).comp (by fun_prop)))
    refine hM.mono' hc.aestronglyMeasurable (Eventually.of_forall fun z=>?_)
    change ‖f z.1*(g z.2*F.read (z.1 • axis 0+spaceVector y+z.2) u v)‖≤_
    rw [norm_mul,norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (F.bound _ _ _) (norm_nonneg _)) (norm_nonneg _)
  calc
    _=∫ t:ℝ,∫ x:Momentum,G t x:=by
      apply integral_congr_ae
      filter_upwards with t
      change f t*(∫ x:Momentum,g x*F.read (t • axis 0+spaceVector y+x) u v)=_
      rw [←integral_const_mul]
    _=∫ x:Momentum,∫ t:ℝ,G t x:=integral_integral_swap hI
    _=_:=by
      apply integral_congr_ae
      filter_upwards with x
      rw [actualShiftUnitTimeMap_matrix F hT f y x]
      unfold G
      simp_rw [mul_left_comm (f _) (g x),integral_const_mul]
include hT in
theorem actualShapeUnitTimeMap_H (v:S.resolution.smooth):
    (actualUnitTimeMap (actualShapeAveragePointForm S F g) y f v:H)=
      ∫ x:Momentum,g x • (S.shiftCore x (actualUnitTimeMap F y f) v:H):=by
  have hreg:=actualUnitTimeMap_regular F y f
  obtain ⟨q,C,hC,hbound⟩:=hreg.shift_bound S
  have hI:Integrable (fun x:Momentum=>g x • (S.shiftCore x (actualUnitTimeMap F y f) v:H)):=by
    apply (g.integrable.norm.mul_const (C*S.resolution.pieces.p q v)).mono'
      (g.continuous.smul (hreg.shift_cont S v)).aestronglyMeasurable
    exact Eventually.of_forall fun x=>by rw [norm_smul];exact mul_le_mul_of_nonneg_left (hbound x v) (norm_nonneg _)
  let a:H:=actualUnitTimeMap (actualShapeAveragePointForm S F g) y f v
  let b:H:=∫ x:Momentum,g x • (S.shiftCore x (actualUnitTimeMap F y f) v:H)
  have hc:IsClosed {u:H|⟪u,a⟫_ℂ=⟪u,b⟫_ℂ}:=
    isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
  have hs:(S.resolution.smooth:Set H)⊆{u:H|⟪u,a⟫_ℂ=⟪u,b⟫_ℂ}:=by
    intro u hu
    have h (u:S.resolution.smooth):⟪(u:H),a⟫_ℂ=⟪(u:H),b⟫_ℂ:=by
      unfold a b
      rw [←integral_inner hI,actualShapeUnitTimeMap_matrix F hT f y g]
      apply integral_congr_ae
      filter_upwards with x
      rw [inner_smul_right]
    exact h ⟨u,hu⟩
  apply ext_inner_left ℂ
  intro u
  have hu:u∈closure (S.resolution.smooth:Set H):=by rw [S.resolution.dense.closure_eq];trivial
  exact (closure_minimal hs hc) hu
#print axioms XuGap.actualShiftUnitTimeMap_matrix
#print axioms XuGap.actualShapeUnitTimeMap_matrix
#print axioms XuGap.actualShapeUnitTimeMap_H
end XuGap
