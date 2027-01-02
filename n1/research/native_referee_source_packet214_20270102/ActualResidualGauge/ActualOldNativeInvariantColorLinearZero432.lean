import OriginalActualRepairCompactAngle851
import ActualOldFrameExpGauge432
import Mathlib.Analysis.Normed.Module.Basic
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualRepairCompactAngle851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 2000000
/-- Actual native unit quaternion corresponding to iσ_c. Its adjoint
action is the physical π rotation about the chosen Cartan axis. -/
def actualOldNativePiColorRotation432(c:Fin 3):SU2:=
  unitQuat 0 (if c=2 then 1 else 0) (if c=1 then 1 else 0) (if c=0 then 1 else 0)
    (by fin_cases c <;> norm_num [Fin.isValue] <;> decide)
theorem actualOldNativePiColorRotationFund432(c:Fin 3):
    fundamental (actualOldNativePiColorRotation432 c)=colorBasis c:=by
  unfold actualOldNativePiColorRotation432
  rw [unitQuat_fund]
  fin_cases c <;> ext i j <;> fin_cases i <;> fin_cases j <;> norm_num [quat,colorBasis] <;> decide

theorem actualOldNativePiColorRotationAdj432(c a b:Fin 3):
    adjColor (actualOldNativePiColorRotation432 c) a b=
      if a=b then (if b=c then 1 else -1) else 0:=by
  unfold adjColor
  rw [actualOldNativePiColorRotationFund432]
  fin_cases c <;> fin_cases a <;> fin_cases b <;>
    norm_num [colorBasis,traceReal,Matrix.trace,Matrix.mul_apply,Matrix.star_apply,Matrix.conjTranspose_apply,Matrix.vecMul, dotProduct,Fin.sum_univ_two,
      Complex.add_re,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.I_sq] <;> decide

variable {J:Type}[Fintype J]
def actualOldNativePiColorRotateInput432(c:Fin 3)(v:J×Fin 3→ℝ):J×Fin 3→ℝ:=
  fun i=>∑b:Fin 3,adjColor (actualOldNativePiColorRotation432 c) i.2 b*v (i.1,b)

theorem actualOldNativePiColorRotateInputRead432(c:Fin 3)(v:J×Fin 3→ℝ)(i:J×Fin 3):
    actualOldNativePiColorRotateInput432 c v i=if i.2=c then v i else -v i:=by
  unfold actualOldNativePiColorRotateInput432
  simp_rw [actualOldNativePiColorRotationAdj432]
  rw [Finset.sum_eq_single i.2]
  · rcases i with ⟨i,a⟩; by_cases h:a=c <;> simp [h]
  · intro b _ hb
    rw [if_neg (Ne.symm hb),zero_mul]
  · simp

theorem actualOldNativePiColorRotateSum432(v:J×Fin 3→ℝ):
    (∑c:Fin 3,actualOldNativePiColorRotateInput432 c v) = -v:=by
  funext i
  simp only [Finset.sum_apply,Pi.neg_apply,actualOldNativePiColorRotateInputRead432,Fin.sum_univ_three]
  rcases i with ⟨j,c⟩
  fin_cases c <;> simp [Fin.ext_iff] <;> ring

/-- The first derivative of a genuinely globally color invariant
scalar has no nonzero linear color source. Apply this to the actual
same closed contour derivative, not a fitted numerical R coefficient. -/
theorem actualOldNativeInvariantColorLinearZero432
    (D:(J×Fin 3→ℝ)→ₗ[ℝ]ℝ)(h:∀c v,D (actualOldNativePiColorRotateInput432 c v)=D v):
    D=0:=by
  ext v
  have he:=congrArg D (actualOldNativePiColorRotateSum432 v)
  rw [map_sum,map_neg] at he
  simp_rw [h] at he
  have hh:3*D v= -D v:=by simpa [Fin.sum_univ_three] using he
  change D v=0
  linarith
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePiColorRotationAdj432
#print axioms Step17Source.Occupied.Marked.actualOldNativeInvariantColorLinearZero432
