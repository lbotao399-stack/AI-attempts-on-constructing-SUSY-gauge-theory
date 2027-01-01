import ActualPortFullMajoranaBasisDet432
import ActualPortBerezinCovariance432
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Actual full lattice color basis changes preserve the undivided
Berezin integral and the adjoint-overlap operator (the fixed phase
leaves conjugation unchanged). -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 800000

theorem actualPortMajoranaFieldPhase432 (N:Side):
    (actualPortColorChange432 N actualPortMajoranaColorUnit432).val =
      Complex.I • (actualPortColorChange432 N actualPortColorPauliUnitary432).val := by
  change jump (Equiv.refl (Site N)) (fun _=>
    (1:Op SpinIdx) ⊗ₖ (Complex.I • actualPortAdjointLightIntertwiner432)) = _
  simp only [Matrix.kronecker_smul]
  change jump (Equiv.refl (Site N)) (Complex.I • (fun _=>
    (1:Op SpinIdx) ⊗ₖ actualPortAdjointLightIntertwiner432))=_
  rw [jump_smul]
  rfl

theorem actualPortMajoranaFieldTwist432 (N:Side)(D:Op (Tx N (Fin 3))):
    twist (actualPortColorChange432 N actualPortMajoranaColorUnit432) D =
      twist (actualPortColorChange432 N actualPortColorPauliUnitary432) D := by
  rw [twist_formula,twist_formula,actualPortMajoranaFieldPhase432]
  simp only [star_smul,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,smul_smul]
  have hi: Complex.I*star Complex.I=1 := by
    change Complex.I * (starRingEnd ℂ) Complex.I=1
    rw [Complex.conj_I,mul_neg,Complex.I_mul_I,neg_neg]
  rw [mul_comm (star Complex.I) Complex.I,hi,one_smul]

theorem actualPortMajoranaFieldBerezin432 (N:Side)[LinearOrder (Tx N (Fin 3))]
    (O:actualPortGrass432 (Tx N (Fin 3))):
    actualPortBerezinLight432 (ExteriorAlgebra.map
      ((actualPortColorChange432 N actualPortMajoranaColorUnit432).valᵀ).toLin' O) =
        actualPortBerezinLight432 O := by
  rw [actualPortBerezinMapApply432,LinearMap.det_toLin',Matrix.det_transpose,
    actualPortFullMajoranaBasisDet432,one_mul]
end
end Paper
#print axioms Paper.actualPortMajoranaFieldPhase432
#print axioms Paper.actualPortMajoranaFieldTwist432
#print axioms Paper.actualPortMajoranaFieldBerezin432
