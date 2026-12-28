import XuGap.ProjectedInverse
import XuGap.CrossedKernel
import XuGap.PartnerOrientation

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Charge transport and skew forms for the full height blocks

The contact kernel includes the origin. The centered line kernel
will only be used at positive squared heights.
-/

variable {n : ℕ}

theorem charge_adjoint : star (charge (n := n)) = -charge := by
  change (charge.map conj)ᵀ = -charge
  rw [charge_real,charge_transpose]

theorem charge_right_inverse : charge * (-charge (n := n)) = 1 := by
  rw [mul_neg,charge_square,neg_neg]

theorem charge_skew_form {B : Op n} (h : Bᵀ * charge = charge * B) :
    (B * (-charge))ᵀ = -(B * (-charge)) := by
  have a := congrArg (fun M : Op n => -charge * M * (-charge)) h
  dsimp only at a
  rw [mul_assoc, mul_assoc,charge_right_inverse,mul_one,← mul_assoc,charge_inverse,one_mul] at a
  rw [Matrix.transpose_mul,Matrix.transpose_neg,charge_transpose,← a,neg_mul]

variable [NeZero n] {U : Config n} {β : ℝ}

def contactAtom (U : Config n) (s : ℝ) : Op n :=
  atom U s * (-charge)

theorem adjoint_transfers (ha : gaugeDensity β U ≠ 0) :
    (star (overlap U))ᵀ * charge = charge * star (overlap U) := by
  have h : star (overlap U) = (singularGram U + singularGram U) - overlap U := by
    rw [← singular_sum ha,add_sub_cancel_left]
  rw [h,Matrix.transpose_sub,Matrix.transpose_add,sub_mul,add_mul,singular_charge ha,
    move_charge ha,mul_sub,mul_add]

theorem inverse_transfers (ha : gaugeDensity β U ≠ 0) (s : ℝ) :
    (inverseAtom U s)ᵀ * charge = charge * inverseAtom U s := by
  rw [inverseAtom,Matrix.transpose_smul,Matrix.transpose_mul,Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm,mul_assoc,atom_charge ha,← mul_assoc,adjoint_transfers ha,
    mul_assoc,atom_star_overlap ha]

theorem centered_transfers (ha : gaugeDensity β U ≠ 0) (s : ℝ) :
    (centeredAtom U s)ᵀ * charge = charge * centeredAtom U s := by
  rw [centeredAtom,Matrix.transpose_sub,sub_mul,inverse_transfers ha,atom_charge ha,mul_sub]

theorem line_skew (ha : gaugeDensity β U ≠ 0) (s : ℝ) :
    (lineAtom U s)ᵀ = -lineAtom U s :=
  charge_skew_form (centered_transfers ha s)

theorem contact_skew (ha : gaugeDensity β U ≠ 0) (s : ℝ) :
    (contactAtom U s)ᵀ = -contactAtom U s :=
  charge_skew_form (atom_charge ha s)

theorem project_contact (ha : gaugeDensity β U ≠ 0) (s : ℝ) :
    atom U s * contactAtom U s = contactAtom U s := by
  rw [contactAtom,← mul_assoc,(atom_fibre ha s).sq]

#print axioms XuGap.OriginalMeasure.Occupied.charge_adjoint
#print axioms XuGap.OriginalMeasure.Occupied.charge_right_inverse
#print axioms XuGap.OriginalMeasure.Occupied.charge_skew_form
#print axioms XuGap.OriginalMeasure.Occupied.adjoint_transfers
#print axioms XuGap.OriginalMeasure.Occupied.inverse_transfers
#print axioms XuGap.OriginalMeasure.Occupied.centered_transfers
#print axioms XuGap.OriginalMeasure.Occupied.line_skew
#print axioms XuGap.OriginalMeasure.Occupied.contact_skew
#print axioms XuGap.OriginalMeasure.Occupied.project_contact

end XuGap.OriginalMeasure.Occupied
