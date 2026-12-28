import XuGap.NativeColorMatrixBridge947
import XuGap.NativeReflectedTransportedBand947
namespace XuGap.NativePhysicalColorTensor947
noncomputable section
open scoped BigOperators InnerProductSpace
open XuGap.MagneticSpin947 XuGap.ActualNativeSpinColorLift XuGap.ActualNativeColorNorm
open XuGap.NativeColorMatrixBridge947 XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.NativeDonorSpinBridge947 XuGap.NativeReflectedDirac947 XuGap.NativeReflectedBandKernel947 XuGap.NativeReflectedTransportedBand947
abbrev ColorLin:=Color→L[ℂ]Color
abbrev PhysSC:=SpinColor Spin

/-- Apply the actual color Hilbert-space operator to every fixed spin
column in the same physical spin-color tensor, without constructing
an unrelated finite operator or fitting color coefficients. -/
def colorActionLinear (A:ColorLin):PhysSC→ₗ[ℂ]PhysSC where
  toFun u:=(WithLp.equiv 2 (Fin 3→Spin)).symm
    (fun i=>(WithLp.equiv 2 (Fin 4→ℂ)).symm (fun s=>A (spinColumn u s) i))
  map_add' u v:=by
    apply PiLp.ext
    intro i
    apply PiLp.ext
    intro s
    change A (spinColumn (u+v) s) i=A (spinColumn u s) i+A (spinColumn v s) i
    have h:spinColumn (u+v) s=spinColumn u s+spinColumn v s:=by apply PiLp.ext;intro j;rfl
    rw [h,map_add]
    rfl
  map_smul' c u:=by
    apply PiLp.ext
    intro i
    apply PiLp.ext
    intro s
    change A (spinColumn (c • u) s) i=c*A (spinColumn u s) i
    have h:spinColumn (c • u) s=c • spinColumn u s:=by apply PiLp.ext;intro j;rfl
    rw [h,map_smul]
    rfl

def colorAction (A:ColorLin):PhysSC→L[ℂ]PhysSC:=(colorActionLinear A).toContinuousLinearMap

theorem colorAction_entry (A:ColorLin) (u:PhysSC) (i:Fin 3) (s:Fin 4):
    colorAction A u i s=A (spinColumn u s) i:=rfl

theorem colorAction_column (A:ColorLin) (u:PhysSC) (s:Fin 4):
    spinColumn (colorAction A u) s=A (spinColumn u s):=by
  apply PiLp.ext
  intro i
  exact colorAction_entry A u i s

theorem colorAction_norm (A:ColorLin):‖colorAction A‖≤‖A‖:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro u
  apply le_of_sq_le_sq _ (by positivity)
  rw [spinColumn_norm_sum,mul_pow,spinColumn_norm_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  rw [colorAction_column,←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2

theorem colorAction_mul (A B:ColorLin):colorAction (A*B)=colorAction A*colorAction B:=by
  apply ContinuousLinearMap.ext
  intro u
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro s
  change colorAction (A*B) u i s=colorAction A (colorAction B u) i s
  rw [colorAction_entry,colorAction_entry,colorAction_column]
  rfl

theorem colorAction_one:colorAction (1:ColorLin)=1:=by
  apply ContinuousLinearMap.ext
  intro u
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro s
  rw [colorAction_entry,ContinuousLinearMap.one_apply]
  rfl

/-- This actual color-column action agrees exactly with the original
matrix lift whenever the color operator is that matrix's ordinary
Euclidean action. No extra field normalization or volume factor. -/
theorem colorAction_matrix (B:Matrix (Fin 3) (Fin 3) ℂ):
    colorAction (colorOp B)=colorLift B:=by
  apply ContinuousLinearMap.ext
  intro u
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro s
  rw [colorAction_entry]
  have h:=congrArg (fun v:Color=>v i) (colorLift_column B u s)
  exact h.symm

theorem spinColumn_SColor (u:PhysSC) (s:Fin 4):
    spinColumn (SColor u) s=slotSign s • spinColumn u (slotSwap s):=by
  apply PiLp.ext
  intro i
  change spinLift SCLM u i s=_
  rw [spinLift_apply]
  exact reflectSpin_entry (u i) s

theorem colorAction_SColor (A:ColorLin):Commute SColor (colorAction A):=by
  change SColor*colorAction A=colorAction A*SColor
  apply ContinuousLinearMap.ext
  intro u
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro s
  change spinLift SCLM (colorAction A u) i s=colorAction A (SColor u) i s
  rw [spinLift_apply]
  change reflectSpin (colorAction A u i) s=_
  rw [reflectSpin_entry,colorAction_entry,colorAction_entry,spinColumn_SColor,map_smul,PiLp.smul_apply,smul_eq_mul]

def physicalAdjoint (u:U):PhysSC→L[ℂ]PhysSC:=colorAction (colorAd u)

theorem physicalAdjoint_norm (u:U) (hu:SU u):‖physicalAdjoint u‖≤1:=
  (colorAction_norm _).trans (colorAd_norm_le u hu)

theorem physicalAdjoint_mul (u v:U):physicalAdjoint (u*v)=physicalAdjoint u*physicalAdjoint v:=by
  simp [physicalAdjoint,colorAd_mul,colorAction_mul]

theorem physicalAdjoint_SColor (u:U):Commute SColor (physicalAdjoint u):=colorAction_SColor _

end
end XuGap.NativePhysicalColorTensor947
#print axioms XuGap.NativePhysicalColorTensor947.colorAction_entry
#print axioms XuGap.NativePhysicalColorTensor947.colorAction_column
#print axioms XuGap.NativePhysicalColorTensor947.colorAction_norm
#print axioms XuGap.NativePhysicalColorTensor947.colorAction_mul
#print axioms XuGap.NativePhysicalColorTensor947.colorAction_one
#print axioms XuGap.NativePhysicalColorTensor947.colorAction_matrix
#print axioms XuGap.NativePhysicalColorTensor947.spinColumn_SColor
#print axioms XuGap.NativePhysicalColorTensor947.colorAction_SColor
#print axioms XuGap.NativePhysicalColorTensor947.physicalAdjoint_norm
#print axioms XuGap.NativePhysicalColorTensor947.physicalAdjoint_mul
#print axioms XuGap.NativePhysicalColorTensor947.physicalAdjoint_SColor
