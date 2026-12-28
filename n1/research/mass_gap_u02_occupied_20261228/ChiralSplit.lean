import XuGap.OccupiedProjector

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Chiral blocks, the skew rotation, and the actual Majorana matrix
-/

variable {n : ℕ}

theorem chir_transpose : (chir (n := n))ᵀ = chir := by
  ext i j
  simp only [Matrix.transpose_apply,chir,liftSpin,grading_entry]
  by_cases e : i.2.1 = j.2.1
  · rw [e]
    simp only [@eq_comm _ j.1 i.1,@eq_comm _ j.2.2 i.2.2]
  · simp [e,Ne.symm e]

theorem pos_transpose : (posChir n)ᵀ = posChir n := by
  rw [posChir,upper,Matrix.transpose_smul,Matrix.transpose_add,Matrix.transpose_one,chir_transpose]

theorem neg_transpose : (negChir n)ᵀ = negChir n := by
  rw [negChir,Matrix.transpose_sub,Matrix.transpose_one,pos_transpose]

theorem pos_J : posChir n * Jslot n = Jslot n * posChir n := by
  have t := (pos_quat (n := n)).transposed
  rwa [pos_transpose] at t

theorem neg_J : negChir n * Jslot n = Jslot n * negChir n := by
  have t := (neg_quat (n := n)).transposed
  rwa [neg_transpose] at t

theorem pos_neg : posChir n * negChir n = 0 := by
  rw [negChir,mul_sub,mul_one,pos_quat.sq,sub_self]

theorem neg_pos : negChir n * posChir n = 0 := by
  rw [negChir,sub_mul,one_mul,pos_quat.sq,sub_self]

theorem chir_blocks : chir (n := n) = posChir n - negChir n := by
  rw [negChir,posChir,upper]
  module

def posJ (n : ℕ) : Op n := posChir n * Jslot n

theorem posJ_transpose : (posJ n)ᵀ = -posJ n := by
  rw [posJ,Matrix.transpose_mul,Jslot_t,pos_transpose,neg_mul,pos_J]

theorem posJ_sq : posJ n * posJ n = -posChir n := by
  rw [posJ,mul_assoc,← mul_assoc (Jslot n),← pos_J,mul_assoc _ (Jslot n),
    Jslot_sq,mul_neg,mul_one,mul_neg,pos_quat.sq]

theorem posJ_neg : posJ n * negChir n = 0 := by
  rw [posJ,pos_J,mul_assoc,pos_neg,mul_zero]

theorem neg_posJ : negChir n * posJ n = 0 := by
  rw [posJ,← mul_assoc,neg_pos,zero_mul]

theorem neg_C : negChir n * charge = Jslot n * negChir n := by
  rw [charge_factor]
  change negChir n * (-Jslot n * chir) = _
  rw [← mul_assoc,mul_neg,neg_J,neg_mul,mul_assoc,chir_blocks,mul_sub,
    neg_pos,neg_quat.sq,zero_sub,mul_neg,neg_neg]

theorem posJ_C : posJ n * charge = posChir n := by
  rw [charge_factor]
  change posJ n * (-Jslot n * chir) = _
  rw [posJ,← mul_assoc,mul_neg,mul_assoc,Jslot_sq,mul_neg,mul_one,
    neg_neg,chir_blocks,mul_sub,pos_quat.sq,pos_neg,sub_zero]

#print axioms XuGap.OriginalMeasure.Occupied.chir_transpose
#print axioms XuGap.OriginalMeasure.Occupied.pos_transpose
#print axioms XuGap.OriginalMeasure.Occupied.neg_transpose
#print axioms XuGap.OriginalMeasure.Occupied.pos_J
#print axioms XuGap.OriginalMeasure.Occupied.neg_J
#print axioms XuGap.OriginalMeasure.Occupied.pos_neg
#print axioms XuGap.OriginalMeasure.Occupied.neg_pos
#print axioms XuGap.OriginalMeasure.Occupied.chir_blocks
#print axioms XuGap.OriginalMeasure.Occupied.posJ_transpose
#print axioms XuGap.OriginalMeasure.Occupied.posJ_sq
#print axioms XuGap.OriginalMeasure.Occupied.posJ_neg
#print axioms XuGap.OriginalMeasure.Occupied.neg_posJ
#print axioms XuGap.OriginalMeasure.Occupied.neg_C
#print axioms XuGap.OriginalMeasure.Occupied.posJ_C

end XuGap.OriginalMeasure.Occupied
