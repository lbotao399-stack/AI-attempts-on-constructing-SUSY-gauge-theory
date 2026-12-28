import XuGap.ActualPointLabelLinearRead
import XuGap.RealCutoff
noncomputable section
open scoped InnerProductSpace
namespace XuGap
variable {H ι V:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [AddCommGroup V] [Module ℂ V] {S:JointSpectrum H}
 (F:ContinuumFields S.resolution ι) (P:PointMultiplet F.susy V SpaceTest)
 (K:ActualPointCompactRegistration F P) (p:Bool) (e:ℝ) (x:Momentum)
def actualPointLabelPointLinear:V→ₗ[ℂ](H→L[ℂ]H) where
  toFun v:=physicalPoint (F.form (K.label p v)) e x
  map_add' v w:=by
    apply ContinuousLinearMap.ext
    intro z
    apply ext_inner_left ℂ
    intro u
    rw [ContinuousLinearMap.add_apply,inner_add_right,physicalPoint_element,physicalPoint_element,physicalPoint_element]
    exact actualPointLabel_read_add F P K p v w x _ _
  map_smul' c v:=by
    apply ContinuousLinearMap.ext
    intro z
    apply ext_inner_left ℂ
    intro u
    rw [RingHom.id_apply,ContinuousLinearMap.smul_apply,inner_smul_right,physicalPoint_element,physicalPoint_element]
    exact actualPointLabel_read_smul F P K p c v x _ _
theorem actualPointLabelPointLinear_apply (v:V):
    actualPointLabelPointLinear F P K p e x v=physicalPoint (F.form (K.label p v)) e x:=rfl
#print axioms XuGap.actualPointLabelPointLinear
#print axioms XuGap.actualPointLabelPointLinear_apply
end XuGap
