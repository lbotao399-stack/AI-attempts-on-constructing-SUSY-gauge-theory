import ActualPortSU2MatrixGroup432
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Actual symmetric-square matter basis of the upstream SU(2) port
and the literal real Pauli basis of the target are unitarily intertwined.
The phase is fixed by the map from symmetric matrices S to S ε.
No equality of the distinct bases is assumed. -/
namespace Paper
open Matrix
noncomputable section
set_option maxHeartbeats 8000000
local notation "r" => YM.CF.SU.rt
local notation "iC" => Complex.I

def actualPortTargetPauli432 : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0,1;1,0],!![0,-Complex.I;Complex.I,0],!![1,0;0,-1]]
def actualPortTargetAdjoint432 (g:TargetMatrixSU2) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun a b => (1/2) * Matrix.trace (actualPortTargetPauli432 a *
    (g.val * actualPortTargetPauli432 b * star g.val))

def actualPortAdjointLightIntertwiner432 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![r/2,0,-r/2; iC*r/2,0,iC*r/2; 0,-1,0]

theorem actualPortAdjointLightIntertwinerUnitary432 :
    star actualPortAdjointLightIntertwiner432 * actualPortAdjointLightIntertwiner432 = 1 ∧
      actualPortAdjointLightIntertwiner432 * star actualPortAdjointLightIntertwiner432 = 1 := by
  have h : r*r=2 := YM.CF.SU.rt_sq
  have hr : (starRingEnd ℂ) r=r := YM.CF.SU.rt_star
  have hr2 : r^2=2 := by rw [pow_two,h]
  constructor <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [actualPortAdjointLightIntertwiner432,Matrix.star_apply,Matrix.mul_apply,Fin.sum_univ_three,hr] <;>
    ring_nf <;> simp only [Complex.I_sq,hr2,hr, map_ofNat] <;> norm_num <;> ring

private theorem actualPortLightStarAdjugate432 (u:YM.CF.SU.E) :
    star (YM.CF.SU.fund u)=adjugate (YM.CF.SU.fund u) := by
  rw [← mul_one (star (YM.CF.SU.fund u)),← show YM.CF.SU.fund u*adjugate (YM.CF.SU.fund u)=1 from by
    rw [mul_adjugate,YM.CF.SU.fund_det,one_smul],← mul_assoc,
    (YM.CF.SU.fund_U u).1,one_mul]

theorem actualPortAdjointLightIntertwiner432_spec (u:YM.CF.SU.E) :
    actualPortTargetAdjoint432 (actualPortSU2MatrixEquiv432 u) * actualPortAdjointLightIntertwiner432 =
      actualPortAdjointLightIntertwiner432 * YM.CF.SU.each (YM.CF.SU.fund u) := by
  have hr : r^2=2 := by rw [pow_two,YM.CF.SU.rt_sq]
  have hi3 : iC^3 = -iC := by
    calc
      iC^3 = iC^2*iC := by ring
      _ = -iC := by rw [Complex.I_sq]; ring
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [actualPortAdjointLightIntertwiner432,actualPortTargetAdjoint432,actualPortTargetPauli432,YM.CF.SU.each,Matrix.mul_apply,
      Matrix.trace_fin_two,Fin.sum_univ_three,Fin.sum_univ_two,actualPortLightStarAdjugate432,
      Matrix.adjugate_fin_two] <;>
    ring_nf <;> (try simp only [Complex.I_sq,hi3,hr]) <;> ring

end
end Paper
#print axioms Paper.actualPortAdjointLightIntertwinerUnitary432
#print axioms Paper.actualPortAdjointLightIntertwiner432_spec
