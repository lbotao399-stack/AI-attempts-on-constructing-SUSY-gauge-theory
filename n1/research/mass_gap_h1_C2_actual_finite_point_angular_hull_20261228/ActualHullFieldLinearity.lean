import XuGap.ActualCompactTestDetection
import XuGap.ActualPhysicalPointSample
noncomputable section
open MeasureTheory
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H ι L V:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] [AddCommGroup V] [Module ℂ V] {S:JointSpectrum H}
 (X:ContinuumSector S L ι) (label:V→ι)
 (hAdd:∀ v w (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
   (X.fields.smear (label (v+w)) f).act=(X.fields.smear (label v) f).act+(X.fields.smear (label w) f).act)
 (hSmul:∀ c:ℂ,∀ v:V,∀ f:SpaceTest,HasCompactSupport (⇑f:Momentum→ℂ)→
   (X.fields.smear (label (c • v)) f).act=c • (X.fields.smear (label v) f).act)
include hAdd in
omit [Module ℂ V] in
theorem actualHullPoint_add (E:ℝ) (v w:V) (x:Momentum):
    physicalPoint (X.fields.form (label (v+w))) E x=
      physicalPoint (X.fields.form (label v)) E x+physicalPoint (X.fields.form (label w)) E x:=by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro z
  rw [ContinuousLinearMap.add_apply,inner_add_right,physicalPoint_element,physicalPoint_element,physicalPoint_element]
  let U:=(S.input E).includeBand z
  let W:=(S.input E).includeBand y
  let G (t:Momentum):=(X.fields.form (label (v+w))).read t U W-
    ((X.fields.form (label v)).read t U W+(X.fields.form (label w)).read t U W)
  have hG:Continuous G:=((X.fields.form (label (v+w))).continuous U W).sub
    (((X.fields.form (label v)).continuous U W).add ((X.fields.form (label w)).continuous U W))
  have h:=actualCompactTest_detect G hG (fun f hf=>?_) x
  · exact sub_eq_zero.mp h
  have he:=congrArg (fun A:Module.End ℂ S.resolution.smooth=>⟪(U:H),(A W:H)⟫_ℂ) (hAdd v w f hf)
  simp only [LinearMap.add_apply,Submodule.coe_add,inner_add_right] at he
  rw [X.fields.sample _ f hf,X.fields.sample _ f hf,X.fields.sample _ f hf] at he
  have hI (a:ι):Integrable (fun y=>f y*(X.fields.form a).read y U W):=
    (f.continuous.mul ((X.fields.form a).continuous U W)).integrable_of_hasCompactSupport hf.mul_right
  unfold G
  simp_rw [mul_sub,mul_add]
  let A (y:Momentum):=f y*(X.fields.form (label (v+w))).read y U W
  let B (y:Momentum):=f y*(X.fields.form (label v)).read y U W
  let C (y:Momentum):=f y*(X.fields.form (label w)).read y U W
  change (∫ y,A y-(B+C) y)=0
  rw [integral_sub (hI (label (v+w))) ((hI (label v)).add (hI (label w)))]
  change (∫ y,A y)-(∫ y,B y+C y)=0
  rw [integral_add (hI (label v)) (hI (label w))]
  change (∫ y,f y*(X.fields.form (label (v+w))).read y U W)-_=0
  rw [he,sub_self]
include hSmul in
theorem actualHullPoint_smul (E:ℝ) (c:ℂ) (v:V) (x:Momentum):
    physicalPoint (X.fields.form (label (c • v))) E x=c • physicalPoint (X.fields.form (label v)) E x:=by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro z
  rw [ContinuousLinearMap.smul_apply,inner_smul_right,physicalPoint_element,physicalPoint_element]
  let U:=(S.input E).includeBand z
  let W:=(S.input E).includeBand y
  let G (t:Momentum):=(X.fields.form (label (c • v))).read t U W-c*(X.fields.form (label v)).read t U W
  have hG:Continuous G:=((X.fields.form (label (c • v))).continuous U W).sub
    (continuous_const.mul ((X.fields.form (label v)).continuous U W))
  have h:=actualCompactTest_detect G hG (fun f hf=>?_) x
  · exact sub_eq_zero.mp h
  have he:=congrArg (fun A:Module.End ℂ S.resolution.smooth=>⟪(U:H),(A W:H)⟫_ℂ) (hSmul c v f hf)
  simp only [LinearMap.smul_apply,Submodule.coe_smul_of_tower,inner_smul_right] at he
  rw [X.fields.sample _ f hf,X.fields.sample _ f hf] at he
  have hI (a:ι):Integrable (fun y=>f y*(X.fields.form a).read y U W):=
    (f.continuous.mul ((X.fields.form a).continuous U W)).integrable_of_hasCompactSupport hf.mul_right
  unfold G
  simp_rw [mul_sub]
  simp_rw [show ∀ y:Momentum,f y*(c*((X.fields.form (label v)).read y U W))=
      c*(f y*((X.fields.form (label v)).read y U W)) by intro y;ring]
  rw [integral_sub (hI (label (c • v))) ((hI (label v)).const_mul c),integral_const_mul,he,sub_self]
def actualHullMoving (E:ℝ):V→ₗ[ℂ] (Momentum→H→L[ℂ] H) where
  toFun v x:=physicalPoint (X.fields.form (label v)) E x
  map_add' v w:=funext (actualHullPoint_add X label hAdd E v w)
  map_smul' c v:=funext (actualHullPoint_smul X label hSmul E c v)
theorem actualHullMoving_eq (E:ℝ) (v:V):
    (actualHullMoving X label hAdd hSmul E) v=S.moving (physicalPoint (X.fields.form (label v)) E 0) E 1:=by
  funext x
  change physicalPoint (X.fields.form (label v)) E x=_
  rw [actualPhysicalPoint_transport X (label v) E x,JointSpectrum.moving,one_smul,
    show compressed (S.cut E) (physicalPoint (X.fields.form (label v)) E 0)=
      physicalPoint (X.fields.form (label v)) E 0 from physicalPoint_nested _ le_rfl _]
#print axioms XuGap.actualHullPoint_add
#print axioms XuGap.actualHullPoint_smul
#print axioms XuGap.actualHullMoving
#print axioms XuGap.actualHullMoving_eq
end XuGap
