import XuGap.WardContactSymmetry
import XuGap.CrossedKernel

/-!
# The actual infinitesimal axial action, with its row correction

The action in the bulk is the overlap axial matrix. The action on
the terminal rows is the continuum grading, without an overlap factor.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
namespace XuGap.WardContact

variable {n k : ℕ} [NeZero n] {β : ℝ} {U : Config n} (ha : gaugeDensity β U ≠ 0)

include ha

theorem bulk :
    (axialQ U)ᵀ * (charge * overlap U) = -((charge * overlap U) * axialQ U) := by
  have h := infinitesimal_axial U β ha
  rw [majoranaMatrix,massive_zero] at h
  exact eq_neg_iff_add_eq_zero.mpr h

theorem charge_right :
    (charge * overlap U) * charge = -(overlap U)ᵀ := by
  rw [← move_charge ha,Matrix.mul_assoc]
  have he : charge (n := n) * charge = -1 := by
    have h := charge_inverse (n := n)
    rw [neg_mul] at h
    exact neg_eq_iff_eq_neg.mp h
  rw [he,Matrix.mul_neg,Matrix.mul_one]

theorem boundary (F : Matrix (Fin k) (Slot n) ℂ) (R : Matrix (Fin k) (Fin k) ℂ)
    (hf : F * chir = Rᵀ * F) :
    (axialQ U)ᵀ * Fᵀ + (charge * overlap U) * (-((charge (n:=n)) * (Fᵀ * R)) : Matrix (Slot n) (Fin k) ℂ) = Fᵀ * R := by
  have h := congrArg Matrix.transpose hf
  rw [Matrix.transpose_mul,grading_transpose,Matrix.transpose_mul,
    Matrix.transpose_transpose] at h
  rw [axialQ,Matrix.transpose_mul,grading_transpose,Matrix.mul_assoc,h,
    Matrix.transpose_sub,Matrix.transpose_one,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_neg,← Matrix.mul_assoc (charge * overlap U) charge,charge_right ha,
    Matrix.neg_mul,neg_neg,sub_add_cancel]

theorem axial_trace (F : Matrix (Fin k) (Slot n) ℂ) (R : Matrix (Fin k) (Fin k) ℂ)
    (hf : F * chir = Rᵀ * F)
    (h : (antisymmetric (majoranaMatrix U 0) charge F).det ≠ 0) :
    (axialQ U).trace = R.trace := by
  refine conserved (charge * overlap U) charge (axialQ U) F R (massless_transpose ha)
    charge_transpose (bulk ha) ?_ ?_
  · rw [Matrix.mul_assoc charge Fᵀ R]
    exact boundary ha F R hf
  change (antisymmetric (majoranaMatrix U masslessTuning) charge F).det ≠ 0 at h
  rwa [majoranaMatrix,massive_zero] at h

#print axioms XuGap.WardContact.bulk
#print axioms XuGap.WardContact.charge_right
#print axioms XuGap.WardContact.boundary
#print axioms XuGap.WardContact.axial_trace

end XuGap.WardContact
