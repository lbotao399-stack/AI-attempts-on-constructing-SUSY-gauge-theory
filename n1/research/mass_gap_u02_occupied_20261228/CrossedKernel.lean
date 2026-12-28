import XuGap.CenteredAction
import XuGap.MassBreaking

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The vanishing mixed coefficient for the two-copy argument

The matrix identity uses only the Majorana transpose, chirality
and the Ginsparg–Wilson identity on the original admitted domain.
-/

open XuGap.ActualU1WilsonFrameU01
variable {n : ℕ}

theorem grading_transpose : (chir (n := n))ᵀ = chir := by
  have h : gradingSpinᵀ = gradingSpin := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  ext i j
  simp only [Matrix.transpose_apply,chir,liftSpin]
  rw [← Matrix.transpose_apply gradingSpin,h]
  simp only [eq_comm (a := j.1),eq_comm (a := j.2.2)]

theorem charge_grading : chir * charge (n := n) = charge * chir := by
  have h : gradingSpin * chargeSpin = chargeSpin * gradingSpin := by
    rw [charge_entries]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_succ,gradingSpin]
  rw [chir,charge,liftSpin_mul,liftSpin_mul,h]

variable [NeZero n] {β : ℝ} {U : Config n}

theorem massless_transpose (ha : gaugeDensity β U ≠ 0) :
    (charge * overlap U)ᵀ = -(charge * overlap U) := by
  rw [← massive_zero]
  have h := skew_majorana β U masslessTuning ha
  ext i j
  simpa only [orderedMatrix,majoranaMatrix,Equiv.symm_apply_apply] using
    h (slotOrder n i) (slotOrder n j)

theorem move_charge (ha : gaugeDensity β U ≠ 0) :
    (overlap U)ᵀ * charge = charge * overlap U := by
  have h := massless_transpose ha
  rwa [Matrix.transpose_mul,charge_transpose,mul_neg,neg_inj] at h

theorem crossed_kernel (ha : gaugeDensity β U ≠ 0) :
    (1-overlap U)ᵀ * chir * (charge * overlap U) =
      (charge * overlap U)ᵀ * chir * (1-overlap U) := by
  have h : (1-overlap U) * chir * overlap U =
      - (overlap U * chir * (1-overlap U)) := by
    rw [sub_mul,one_mul,sub_mul,mul_sub,mul_one,neg_sub,sub_eq_iff_eq_add]
    have e := ginsparg_wilson U β ha
    rw [eq_sub_iff_add_eq.mpr e]
    abel
  rw [massless_transpose ha,Matrix.transpose_sub,Matrix.transpose_one,mul_assoc,
    ← mul_assoc chir,charge_grading,mul_assoc charge,← mul_assoc,sub_mul,one_mul,move_charge ha,
    show charge - charge * overlap U = charge * (1-overlap U) by rw [mul_sub,mul_one],neg_mul,neg_mul]
  simp only [mul_assoc] at h ⊢
  rw [h,mul_neg]

#print axioms XuGap.OriginalMeasure.Occupied.grading_transpose
#print axioms XuGap.OriginalMeasure.Occupied.charge_grading
#print axioms XuGap.OriginalMeasure.Occupied.massless_transpose
#print axioms XuGap.OriginalMeasure.Occupied.move_charge
#print axioms XuGap.OriginalMeasure.Occupied.crossed_kernel

end XuGap.OriginalMeasure.Occupied
