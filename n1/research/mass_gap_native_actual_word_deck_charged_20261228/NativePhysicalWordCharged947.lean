import XuGap.NativePhysicalColorTensor947
import XuGap.NativeDonorColorEntries947
import XuGap.ActualNativeOrderedTransport
namespace XuGap.NativePhysicalWordCharged947
noncomputable section
open scoped BigOperators Matrix
open XuGap.ActualNativeColorNorm XuGap.ActualNativeSpinColorLift
open XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.NativeColorMatrixBridge947 XuGap.NativeDonorColorBridge947
open XuGap.NativePhysicalColorTensor947 XuGap.NativeDonorColorEntries947
open XuGap.MagneticSpin947

def wordChargedMatrix:Matrix (Fin 3) (Fin 3) ℂ:=
  !![1/(Real.sqrt 2:ℂ),-Complex.I/(Real.sqrt 2:ℂ),0;
     1/(Real.sqrt 2:ℂ),Complex.I/(Real.sqrt 2:ℂ),0;
     0,0,1]

theorem wordChargedMatrix_action:colorOp wordChargedMatrix=wordToChargedCLM:=by
  apply ContinuousLinearMap.ext
  intro w
  apply PiLp.ext
  intro i
  rw [colorOp_apply]
  fin_cases i <;> simp [Fin.sum_univ_three,wordChargedMatrix,wordToChargedCLM,
    wordToChargedLinear,wordToCharged] <;> ring

def B:PhysSC→L[ℂ]PhysSC:=colorAction wordToChargedCLM
def C:PhysSC→L[ℂ]PhysSC:=colorAction chargedToWordCLM

theorem wordCharged_inverse_clm:
    chargedToWordCLM*wordToChargedCLM=1 ∧ wordToChargedCLM*chargedToWordCLM=1:=by
  constructor <;> apply ContinuousLinearMap.ext <;> intro v
  · exact (color_bridge_inverse v).1
  · exact (color_bridge_inverse v).2

theorem BC_inverse:C*B=1 ∧ B*C=1:=by
  constructor
  · rw [C,B,←colorAction_mul,wordCharged_inverse_clm.1,colorAction_one]
  · rw [C,B,←colorAction_mul,wordCharged_inverse_clm.2,colorAction_one]

theorem B_isometry (u:PhysSC):‖B u‖=‖u‖:=by
  have h:‖B u‖^2=‖u‖^2:=by
    rw [spinColumn_norm_sum,spinColumn_norm_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [B,colorAction_column]
    exact congrArg (fun r:ℝ=>r^2) (wordToCharged_norm (spinColumn u s))
  nlinarith [norm_nonneg (B u),norm_nonneg u]

theorem B_spin_commute (A:Spin→L[ℂ]Spin):Commute B (spinLift A):=by
  rw [B,←wordChargedMatrix_action,colorAction_matrix]
  exact (spin_color_commute A wordChargedMatrix).symm

theorem B_actual_edge (u:U):
    B*colorLift (donorEntries u)=physicalAdjoint u*B:=by
  rw [←colorAction_matrix,donorEntries_action,B,physicalAdjoint,←colorAction_mul,←colorAction_mul]
  congr 1
  apply ContinuousLinearMap.ext
  intro w
  change wordToCharged (chargedToWord (colorAd u (wordToCharged w)))=
      colorAd u (wordToCharged w)
  exact (color_bridge_inverse _).2

end
end XuGap.NativePhysicalWordCharged947
#print axioms XuGap.NativePhysicalWordCharged947.wordChargedMatrix_action
#print axioms XuGap.NativePhysicalWordCharged947.wordCharged_inverse_clm
#print axioms XuGap.NativePhysicalWordCharged947.BC_inverse
#print axioms XuGap.NativePhysicalWordCharged947.B_isometry
#print axioms XuGap.NativePhysicalWordCharged947.B_spin_commute
#print axioms XuGap.NativePhysicalWordCharged947.B_actual_edge
