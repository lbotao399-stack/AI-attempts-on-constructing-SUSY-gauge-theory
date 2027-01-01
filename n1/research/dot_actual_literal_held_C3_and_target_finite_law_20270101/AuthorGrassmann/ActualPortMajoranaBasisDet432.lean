import ActualPortAdjointLightPairing432

/-! The invariant-form phase convention also makes the actual
three-color change determinant one. Thus the constant color change
has no extra determinant orientation factor in a full Grassmann block. -/
namespace Paper
open Matrix
noncomputable section
set_option maxHeartbeats 200000
theorem actualPortMajoranaBasisDet432 :
    actualPortAdjointLightMajoranaIntertwiner432.det=1 := by
  have h : YM.CF.SU.rt^2=2 := by rw [pow_two,YM.CF.SU.rt_sq]
  have hi4 : Complex.I^4=1 := by
    calc
      Complex.I^4=(Complex.I^2)^2 := by ring
      _=1 := by rw [Complex.I_sq];norm_num
  rw [Matrix.det_fin_three]
  simp [actualPortAdjointLightMajoranaIntertwiner432,actualPortAdjointLightIntertwiner432]
  ring_nf
  simp [h,hi4]

end
end Paper
#print axioms Paper.actualPortMajoranaBasisDet432
