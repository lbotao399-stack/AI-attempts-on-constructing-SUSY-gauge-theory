import ActualPortMajoranaBasisDet432
import ActualPortMajoranaQuadraticCongruence432
import ActualPortAdjointColorHom432
import YM.CF.Mir.Spin

/-! The phase-corrected local color basis has unit determinant at
every physical site and spin, so the finite-volume determinant
Jacobian is identically one, not a volume-dependent phase. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 800000

def actualPortMajoranaColorUnit432 : UNI (Fin 3) :=
  ⟨actualPortAdjointLightMajoranaIntertwiner432,actualPortMajoranaColorUnitary432⟩

theorem actualPortFullMajoranaBasisDet432 (N:Side):
    (actualPortColorChange432 N actualPortMajoranaColorUnit432).val.det=1 := by
  change (jump (Equiv.refl (Site N))
    (fun _ => (1:Op SpinIdx) ⊗ₖ actualPortAdjointLightMajoranaIntertwiner432)).det=1
  rw [YM.CF.Mir.jump_det]
  simp [Matrix.det_kronecker,actualPortMajoranaBasisDet432]

theorem actualPortMajoranaColorTwist432 (D:Op (Fin 3)):
    twist actualPortMajoranaColorUnit432 D = twist actualPortColorPauliUnitary432 D := by
  rw [twist_formula,twist_formula]
  change (Complex.I • actualPortAdjointLightIntertwiner432)*D*
    star (Complex.I • actualPortAdjointLightIntertwiner432)=_
  simp only [star_smul,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,smul_smul]
  have hi: Complex.I*star Complex.I=1 := by
    change Complex.I * (starRingEnd ℂ) Complex.I=1
    rw [Complex.conj_I,mul_neg,Complex.I_mul_I,neg_neg]
  -- Scalar factors commute with each other.
  rw [mul_comm (star Complex.I) Complex.I,hi,one_smul]
  rfl
end
end Paper
#print axioms Paper.actualPortFullMajoranaBasisDet432
#print axioms Paper.actualPortMajoranaColorTwist432
