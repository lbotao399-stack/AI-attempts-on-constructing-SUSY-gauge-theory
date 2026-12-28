import XuGap.ActualShapeAveragePointUniform
import XuGap.ActualUnitTimeMap
import XuGap.ActualContinuumSmearShift
import XuGap.ActualCompactSmearRegular
import XuGap.ActualShapeSmoothApproxMoment
noncomputable section
open MeasureTheory Filter Topology
open scoped SchwartzMap InnerProductSpace
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (i:ι) (g:SpaceTest) (hf:HasCompactSupport (⇑g:Momentum→ℂ))
 (y:Spatial)
def actualCompactShapeEnd:Module.End ℂ S.resolution.smooth:=
  (X.fields.smear i (actualTestShift (spaceVector y) g)).act
include hf in
theorem actualCompactShapeEnd_regular:ActualSeminormRegular S (actualCompactShapeEnd X i g y):=
  actualCompactSmear_regular X.fields i _ (actualTestShift_compact g hf _)
include hf in
theorem actualShapePoint_read (x:Momentum) (u v:S.resolution.smooth):
    (actualShapeAveragePointForm S (X.fields.form i) g).read x u v=
      ⟪(u:H),((X.fields.smear i (actualTestShift x g)).act v:H)⟫_ℂ:=by
  rw [X.fields.sample i _ (actualTestShift_compact g hf x)]
  change (∫ z,g z*(X.fields.form i).read (x+z) u v)=_
  rw [←integral_add_right_eq_self (fun z:Momentum=>actualTestShift x g z*(X.fields.form i).read z u v) x]
  apply integral_congr_ae
  filter_upwards with z
  rw [actualTestShift_apply,add_sub_cancel_right,add_comm]
include hf in
theorem actualShapePoint_read_time (t:ℝ) (u v:S.resolution.smooth):
    (actualShapeAveragePointForm S (X.fields.form i) g).read (t • axis 0+spaceVector y) u v=
      ⟪(u:H),(S.shiftCore (t • axis 0) (actualCompactShapeEnd X i g y) v:H)⟫_ℂ:=by
  rw [actualShapePoint_read X i g hf]
  unfold actualCompactShapeEnd
  rw [show actualTestShift (t • axis 0+spaceVector y) g=
        actualTestShift (t • axis 0) (actualTestShift (spaceVector y) g) from
      (actualTestShift_add _ _ _).symm]
  rw [actualContinuumSmear_shift X i _ (actualTestShift_compact g hf _)]
include hf in
theorem actualShapeInner_integrable (f:TimeTest) (v:S.resolution.smooth):
    Integrable (fun t:ℝ=>f t • (S.shiftCore (t • axis 0) (actualCompactShapeEnd X i g y) v:H)):=by
  have hreg:=actualCompactShapeEnd_regular X i g hf y
  obtain ⟨q,C,hC,h⟩:=hreg.shift_bound S
  refine (f.integrable.norm.mul_const (C*S.resolution.pieces.p q v)).mono'
    (f.continuous.smul ((hreg.shift_cont S v).comp (by fun_prop))).aestronglyMeasurable
    (Eventually.of_forall fun t=>?_ )
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (h _ _) (norm_nonneg _)
include hf in
theorem actualShapeInner_H (f:TimeTest) (v:S.resolution.smooth):
    (actualUnitTimeMap (actualShapeAveragePointForm S (X.fields.form i) g) y f v:H)=
      ∫ t:ℝ,f t • (S.shiftCore (t • axis 0) (actualCompactShapeEnd X i g y) v:H):=by
  let A:H:=actualUnitTimeMap (actualShapeAveragePointForm S (X.fields.form i) g) y f v
  let B:H:=∫ t:ℝ,f t • (S.shiftCore (t • axis 0) (actualCompactShapeEnd X i g y) v:H)
  have hc:IsClosed {u:H|⟪u,A⟫_ℂ=⟪u,B⟫_ℂ}:=
    isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
  have hs:(S.resolution.smooth:Set H)⊆{u:H|⟪u,A⟫_ℂ=⟪u,B⟫_ℂ}:=by
    intro u hu
    have h (u:S.resolution.smooth):⟪(u:H),A⟫_ℂ=⟪(u:H),B⟫_ℂ:=by
      unfold A B
      rw [actualUnitTimeMap_matrix _ (actualShapeAveragePoint_translate _ g (X.translate i)),
        ←integral_inner (actualShapeInner_integrable X i g hf y f v)]
      apply integral_congr_ae
      filter_upwards with t
      rw [inner_smul_right,actualShapePoint_read_time X i g hf y]
    exact h ⟨u,hu⟩
  apply ext_inner_left ℂ
  intro u
  exact (closure_minimal hs hc) (by rw [S.resolution.dense.closure_eq];trivial)
#print axioms XuGap.actualCompactShapeEnd_regular
#print axioms XuGap.actualShapePoint_read
#print axioms XuGap.actualShapePoint_read_time
#print axioms XuGap.actualShapeInner_integrable
#print axioms XuGap.actualShapeInner_H
end XuGap
