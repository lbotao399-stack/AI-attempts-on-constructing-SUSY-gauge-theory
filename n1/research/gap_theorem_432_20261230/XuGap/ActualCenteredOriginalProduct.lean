import XuGap.ActualCenteredProductConstantBounds
import XuGap.ActualContinuumEvenProductFar
import XuGap.ActualShiftCoreAlgebra

noncomputable section

open Filter Topology Set MeasureTheory

open scoped InnerProductSpace SchwartzMap

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (T : JointSpectrum H)

omit [CompleteSpace H] in
theorem actualMoveCore_zero : T.moveCore 0=1 := by
  apply LinearMap.ext
  intro v
  exact Subtype.ext (congrArg (fun A:H→L[ℂ] H=>A v) T.move_zero)

omit [CompleteSpace H] in
theorem actualShiftCore_centeredProduct (x : Momentum) (F G : Module.End ℂ T.resolution.smooth) (c : ℂ) :
    T.shiftCore x (F*G-c • 1)=T.shiftCore x F*T.shiftCore x G-c • 1 := by
  unfold JointSpectrum.shiftCore
  have h1 : T.moveCore (-x)*T.moveCore x=1 := by rw [← actualMoveCore_add,neg_add_cancel,actualMoveCore_zero]
  have h2 : T.moveCore x*T.moveCore (-x)=1 := by rw [← actualMoveCore_add,add_neg_cancel,actualMoveCore_zero]
  simp only [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,mul_assoc,h2]
  rw [← mul_assoc (T.moveCore (-x)) (T.moveCore x),h1,one_mul]

variable {ι L : Type*} [Group L] [TopologicalSpace L] {S : JointSpectrum H} (X : ContinuumSector S L ι)

variable (i : ι) (f g : SpaceTest)

end XuGap
