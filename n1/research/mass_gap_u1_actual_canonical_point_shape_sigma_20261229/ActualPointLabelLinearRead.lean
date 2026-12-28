import XuGap.ActualPointWardCatalogue
import XuGap.ActualCompactTestDetection
noncomputable section
open MeasureTheory Filter Topology
open scoped SchwartzMap InnerProductSpace
namespace XuGap
variable {H ι V:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [AddCommGroup V] [Module ℂ V] {S:JointSpectrum H}
 (F:ContinuumFields S.resolution ι) (P:PointMultiplet F.susy V SpaceTest)
 (K:ActualPointCompactRegistration F P)
 (p:Bool)
theorem actualPointLabel_read_integrable (v:V) (f:SpaceTest) (hf:HasCompactSupport (⇑f:Momentum→ℂ))
    (u w:S.resolution.smooth):
    Integrable (fun x=>f x*(F.form (K.label p v)).read x u w):=
  (f.continuous.mul ((F.form (K.label p v)).continuous u w)).integrable_of_hasCompactSupport hf.mul_right
theorem actualPointLabel_read_add (v w:V) (x:Momentum) (u z:S.resolution.smooth):
    (F.form (K.label p (v+w))).read x u z=
      (F.form (K.label p v)).read x u z+(F.form (K.label p w)).read x u z:=by
  let G (x:Momentum):=(F.form (K.label p (v+w))).read x u z-
      ((F.form (K.label p v)).read x u z+(F.form (K.label p w)).read x u z)
  have hc:Continuous G:=((F.form (K.label p (v+w))).continuous u z).sub
    (((F.form (K.label p v)).continuous u z).add ((F.form (K.label p w)).continuous u z))
  have hz:=actualCompactTest_detect G hc (fun f hf=>?_) x
  · exact sub_eq_zero.mp hz
  have h: (F.smear (K.label p (v+w)) f).act=(F.smear (K.label p v) f).act+(F.smear (K.label p w) f).act:=by
    rw [K.realize _ _ f hf,K.realize _ _ f hf,K.realize _ _ f hf,map_add]
  have hh:=congrArg (fun A:Module.End ℂ S.resolution.smooth=>⟪(u:H),(A z:H)⟫_ℂ) h
  simp only [LinearMap.add_apply,Submodule.coe_add,inner_add_right,F.sample _ f hf] at hh
  unfold G
  simp_rw [mul_sub,mul_add]
  let A (y:Momentum):=f y*(F.form (K.label p (v+w))).read y u z
  let B (y:Momentum):=f y*(F.form (K.label p v)).read y u z
  let C (y:Momentum):=f y*(F.form (K.label p w)).read y u z
  change (∫ y,A y-(B+C) y)=0
  rw [integral_sub (actualPointLabel_read_integrable F P K p (v+w) f hf u z)
    ((actualPointLabel_read_integrable F P K p v f hf u z).add (actualPointLabel_read_integrable F P K p w f hf u z))]
  change (∫ y,A y)-(∫ y,B y+C y)=0
  rw [integral_add (actualPointLabel_read_integrable F P K p v f hf u z)
    (actualPointLabel_read_integrable F P K p w f hf u z)]
  change (∫ y,f y*(F.form (K.label p (v+w))).read y u z)-_=0
  rw [hh,sub_self]
theorem actualPointLabel_read_smul (a:ℂ) (v:V) (x:Momentum) (u w:S.resolution.smooth):
    (F.form (K.label p (a • v))).read x u w=a*(F.form (K.label p v)).read x u w:=by
  let G (x:Momentum):=(F.form (K.label p (a • v))).read x u w-a*(F.form (K.label p v)).read x u w
  have hc:Continuous G:=((F.form (K.label p (a • v))).continuous u w).sub
    (continuous_const.mul ((F.form (K.label p v)).continuous u w))
  have hz:=actualCompactTest_detect G hc (fun f hf=>?_) x
  · exact sub_eq_zero.mp hz
  have h:(F.smear (K.label p (a • v)) f).act=a • (F.smear (K.label p v) f).act:=by
    rw [K.realize _ _ f hf,K.realize _ _ f hf,map_smul]
  have hh:=congrArg (fun A:Module.End ℂ S.resolution.smooth=>⟪(u:H),(A w:H)⟫_ℂ) h
  simp only [LinearMap.smul_apply,Submodule.coe_smul,inner_smul_right,F.sample _ f hf] at hh
  unfold G
  simp_rw [mul_sub,mul_left_comm (f _) a]
  rw [integral_sub (actualPointLabel_read_integrable F P K p (a • v) f hf u w)
    ((actualPointLabel_read_integrable F P K p v f hf u w).const_mul a),integral_const_mul,hh,sub_self]
def actualPointLabelRead (x:Momentum) (u w:S.resolution.smooth):V→ₗ[ℂ]ℂ where
  toFun v:=(F.form (K.label p v)).read x u w
  map_add' v z:=actualPointLabel_read_add F P K p v z x u w
  map_smul' a v:=by simpa only [RingHom.id_apply,smul_eq_mul] using actualPointLabel_read_smul F P K p a v x u w
#print axioms XuGap.actualPointLabel_read_integrable
#print axioms XuGap.actualPointLabel_read_add
#print axioms XuGap.actualPointLabel_read_smul
#print axioms XuGap.actualPointLabelRead
end XuGap
