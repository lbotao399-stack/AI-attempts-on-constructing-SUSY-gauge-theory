import FrameRotations.Angle
import FrameRotations.Nodes
import Recon.Proof.QuarterWeights

/-! The two Euclidean test rotations. The quarter turn has eighth power one and the diagonal leg has infinite order. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib GoT.WardLib.UnitaryMean GoT.WardLib.Reducible
namespace FrameRotations

open Recon.Quarter Complex

theorem turn_det : turn1.det = 1 := by
  simp [turn1,Matrix.det_fin_two]
  linear_combination (1 - I ^ 2) * inv_sq - (1 / 2) * I_sq

def turn : SL2 := ⟨turn1,turn_det⟩

theorem turn_unit : turn.1 ∈ unitary M2 := by
  change turn1 ∈ Matrix.unitaryGroup (Fin 2) ℂ
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [turn1,Matrix.mul_apply,Matrix.star_apply,Fin.sum_univ_two] <;>
    first | ring1 | linear_combination (1 - I ^ 2) * inv_sq - (1 / 2) * I_sq

theorem turn_square : turn1 ^ 2 = !![0, -I; -I, 0] := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turn1,Matrix.mul_apply,Fin.sum_univ_two]
  · linear_combination (1 + I ^ 2) * inv_sq + (1 / 2) * I_sq
  · linear_combination -2 * I * inv_sq
  · linear_combination -2 * I * inv_sq
  · linear_combination (1 + I ^ 2) * inv_sq + (1 / 2) * I_sq

theorem turn_eighth : turn ^ 8 = 1 := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_pow]
  change turn1 ^ 8 = 1
  have f : (turn1 ^ 2) ^ 2 = -1 := by
    rw [turn_square,sq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  rw [show (8 : ℕ) = 2*2*2 by decide,pow_mul,pow_mul,f]
  simp

def first : K := ⟨(Sl2.dg phase,turn),diagonal_unit phase phase_norm,turn_unit⟩
def second : K := ⟨(turn,Sl2.dg phase),turn_unit,diagonal_unit phase phase_norm⟩

end FrameRotations

#print axioms FrameRotations.turn_det
#print axioms FrameRotations.turn_unit
#print axioms FrameRotations.turn_square
#print axioms FrameRotations.turn_eighth
