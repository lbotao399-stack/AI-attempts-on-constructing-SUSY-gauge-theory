import XuGap.SeamTurn

/-!
# A single magnetic sheet on the periodic link torus

The quaternion unit on the first seam anticommutes with the unit on
the second. The defect is central, so the adjoint transport is flat
at this configuration. No second sheet or spin sign is used.
-/

noncomputable section
open Matrix
open scoped Quaternion
namespace XuGap

def magneticCentre : GaugeSU :=
  ⟨(-1 : ℍ), by rw [unitary.mem_iff]; simp⟩

theorem magneticCentre_ne : magneticCentre ≠ 1 := by
  intro h
  have e := congrArg (fun q : GaugeSU => (q : ℍ).re) h
  norm_num [magneticCentre] at e

theorem magneticCentre_sq : magneticCentre * magneticCentre = 1 := by
  apply Subtype.ext
  change (-1 : ℍ) * (-1) = 1
  simp

theorem magneticCentre_inv : magneticCentre⁻¹ = magneticCentre :=
  inv_eq_of_mul_eq_one_right magneticCentre_sq

theorem magneticCentre_comm (u : GaugeSU) : magneticCentre * u = u * magneticCentre := by
  apply Subtype.ext
  change (-1 : ℍ) * (u : ℍ) = (u : ℍ) * -1
  simp

theorem magneticCentre_adj : adjColor magneticCentre = 1 := by
  rw [← adjColor_one]
  ext i j
  simp [adjColor_apply, realRotation, magneticCentre]

def secondTurn : GaugeSU :=
  ⟨(⟨0,0,1,0⟩ : ℍ), by
    rw [unitary.mem_iff]
    constructor <;> apply Quaternion.ext <;> norm_num⟩

theorem secondTurn_matrix :
    adjColor secondTurn = !![-1,0,0; 0,1,0; 0,0,-1] := by
  ext i j
  rw [adjColor_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [realRotation, colorCoords, secondTurn, colorVector, Pi.single_apply] <;> decide

theorem magneticTurns_commutator :
    colourTurn * secondTurn * colourTurn⁻¹ * secondTurn⁻¹ = magneticCentre := by
  have h : colourTurn * secondTurn = magneticCentre * (secondTurn * colourTurn) := by
    apply Subtype.ext
    apply Quaternion.ext <;> norm_num [colourTurn, secondTurn, magneticCentre]
  rw [h]
  simp [mul_assoc]

variable {n : ℕ}

def magneticBox (n : ℕ) : BoxGauge n :=
  fun e => if e.1 e.2 + 1 = 0 then
    if e.2 = 0 then colourTurn else if e.2 = 1 then secondTurn else 1
  else 1

theorem magneticBox_transverse (x : BoxSite n) {i j : Fin 4} (h : i ≠ j) :
    magneticBox n (nextSite x i,j) = magneticBox n (x,j) := by
  simp [magneticBox, nextSite, Pi.single_apply, h.symm]

def magneticFace (x : BoxSite n) (i j : Fin 4) : GaugeSU :=
  if ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) ∧ x i + 1 = 0 ∧ x j + 1 = 0 then
    magneticCentre else 1

theorem magneticFace_comm (x : BoxSite n) (i j : Fin 4) (u : GaugeSU) :
    magneticFace x i j * u = u * magneticFace x i j := by
  unfold magneticFace
  split
  · exact magneticCentre_comm _
  · simp

theorem magneticFace_sq (x : BoxSite n) (i j : Fin 4) :
    magneticFace x i j * magneticFace x i j = 1 := by
  unfold magneticFace
  split
  · exact magneticCentre_sq
  · simp

theorem magneticFace_reverse (x : BoxSite n) (i j : Fin 4) :
    magneticFace x j i = (magneticFace x i j)⁻¹ := by
  unfold magneticFace
  split <;> split <;> first | exact magneticCentre_inv.symm | exact inv_one.symm | tauto

theorem magneticFace_adj (x : BoxSite n) (i j : Fin 4) :
    adjColor (magneticFace x i j) = 1 := by
  unfold magneticFace
  split
  · exact magneticCentre_adj
  · exact adjColor_one

theorem magneticBox_square_sorted (x : BoxSite n) {i j : Fin 4} (h : i < j) :
    squarePath (magneticBox n) x i j = magneticFace x i j := by
  rw [squarePath, magneticBox_transverse x h.ne, magneticBox_transverse x h.ne']
  have hj : j ≠ 0 := by omega
  by_cases hi : i = 0
  · by_cases hj' : j = 1
    · subst i j
      by_cases a : x 0 + 1 = 0 <;> by_cases b : x 1 + 1 = 0 <;>
        simp [magneticBox, magneticFace, a, b, magneticTurns_commutator]
    · simp [magneticBox, magneticFace, hi, hj, hj']
  · have hj' : j ≠ 1 := by omega
    simp [magneticBox, magneticFace, hi, hj, hj']

theorem magneticBox_square (x : BoxSite n) {i j : Fin 4} (h : i ≠ j) :
    squarePath (magneticBox n) x i j = magneticFace x i j := by
  rcases lt_or_gt_of_ne h with hl | hl
  · exact magneticBox_square_sorted x hl
  · rw [squarePath_reverse, magneticBox_square_sorted x hl, magneticFace_reverse x j i]

end XuGap

#print axioms XuGap.magneticCentre_ne
#print axioms XuGap.magneticCentre_sq
#print axioms XuGap.magneticCentre_inv
#print axioms XuGap.magneticCentre_comm
#print axioms XuGap.magneticCentre_adj
#print axioms XuGap.secondTurn_matrix
#print axioms XuGap.magneticTurns_commutator
#print axioms XuGap.magneticBox_transverse
#print axioms XuGap.magneticFace_comm
#print axioms XuGap.magneticFace_sq
#print axioms XuGap.magneticFace_reverse
#print axioms XuGap.magneticFace_adj
#print axioms XuGap.magneticBox_square_sorted
#print axioms XuGap.magneticBox_square
