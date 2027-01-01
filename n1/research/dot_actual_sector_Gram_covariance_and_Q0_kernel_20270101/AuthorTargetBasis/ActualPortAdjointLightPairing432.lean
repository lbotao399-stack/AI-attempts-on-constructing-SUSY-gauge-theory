import ActualPortAdjointLightIntertwiner432
import YM.CF.Matter.Pair

/-! The actual Majorana color form in the upstream symmetric-square
basis is transformed to the literal real Pauli basis. The fixed phase
is essential: the unphased intertwiner produces the opposite sign. -/
namespace Paper
open Matrix
noncomputable section
set_option maxHeartbeats 2500000

def actualPortAdjointLightMajoranaIntertwiner432 : Matrix (Fin 3) (Fin 3) ℂ :=
  Complex.I • actualPortAdjointLightIntertwiner432

theorem actualPortAdjointLightMajoranaIntertwinerSpec432 (u:YM.CF.SU.E) :
    actualPortTargetAdjoint432 (actualPortSU2MatrixEquiv432 u) * actualPortAdjointLightMajoranaIntertwiner432 =
      actualPortAdjointLightMajoranaIntertwiner432 * YM.CF.SU.each (YM.CF.SU.fund u) := by
  unfold actualPortAdjointLightMajoranaIntertwiner432
  rw [Matrix.mul_smul,Matrix.smul_mul,actualPortAdjointLightIntertwiner432_spec]

theorem actualPortAdjointLightMajoranaIntertwinerPair432 :
    actualPortAdjointLightMajoranaIntertwiner432ᵀ * actualPortAdjointLightMajoranaIntertwiner432 =
      YM.CF.SU.Pair.pairing := by
  have h : YM.CF.SU.rt^2=2 := by rw [pow_two,YM.CF.SU.rt_sq]
  have hi4 : Complex.I^4=1 := by
    calc
      Complex.I^4 = (Complex.I^2)^2 := by ring
      _ = 1 := by rw [Complex.I_sq]; norm_num
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [actualPortAdjointLightMajoranaIntertwiner432,actualPortAdjointLightIntertwiner432,
      YM.CF.SU.Pair.pairing,Matrix.mul_apply,Fin.sum_univ_three] <;>
    ring_nf <;> (try simp only [Complex.I_sq,hi4,h]) <;> ring

end
end Paper
#print axioms Paper.actualPortAdjointLightMajoranaIntertwinerSpec432
#print axioms Paper.actualPortAdjointLightMajoranaIntertwinerPair432
