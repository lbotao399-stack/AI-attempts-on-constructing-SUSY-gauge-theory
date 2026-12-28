import XuGap.PhysicalTransport

/-!
# A flat holonomy cancelling two colour seams

Use quaternion i on every seam link. In the adjoint representation
it fixes the first colour and flips the other two. Those two signs
cancel the spin signs, giving two periodic colour components.
-/

noncomputable section
open Matrix
open scoped Quaternion
namespace XuGap

def colourTurn : GaugeSU :=
  ⟨(⟨0,1,0,0⟩ : ℍ), by
    rw [unitary.mem_iff]
    constructor <;> apply Quaternion.ext <;> norm_num⟩

theorem colourTurn_matrix :
    adjColor colourTurn = !![1,0,0; 0,-1,0; 0,0,-1] := by
  ext i j
  rw [adjColor_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [realRotation, colorCoords, colourTurn, colorVector, Pi.single_apply] <;> decide

variable {n : ℕ}

def turnedBox (n : ℕ) : BoxGauge n :=
  fun e => if e.1 e.2 + 1 = 0 then colourTurn else 1

theorem turnedBox_transverse (x : BoxSite n) {i j : Fin 4} (h : i ≠ j) :
    turnedBox n (nextSite x i,j) = turnedBox n (x,j) := by
  simp [turnedBox, nextSite, Pi.single_apply, h.symm]

theorem turnedBox_square (x : BoxSite n) {i j : Fin 4} (h : i ≠ j) :
    squarePath (turnedBox n) x i j = 1 := by
  rw [squarePath, turnedBox_transverse x h, turnedBox_transverse x h.symm]
  unfold turnedBox
  split <;> split <;> simp [mul_assoc]

theorem turnedLink_value (x : BoxSite n) (i : Fin 4) (v : Fin 3 → ℂ) (a : Fin 3) :
    (signedLink (turnedBox n) i x *ᵥ v) a =
      (if a = 0 then spinSeam x i else 1) * v a := by
  rw [signedLink, smul_mulVec_assoc, Pi.smul_apply, smul_eq_mul]
  unfold turnedBox spinSeam
  split
  · rw [colourTurn_matrix]
    fin_cases a <;> simp [mulVec, dotProduct, Fin.sum_univ_three]
  · rw [adjColor_one, one_mulVec]
    simp

variable [NeZero n]

theorem turnedShift_value (v : FullSlot n → ℂ) (i : Fin 4)
    (s : ChiralPair) (x : BoxSite n) (a : Fin 3) :
    (fullShift (turnedBox n) i *ᵥ v) (s,x,a) =
      (if a = 0 then spinSeam x i else 1) * v (s,nextSite x i,a) := by
  rw [fullShift, identity_kronecker_edge]
  simp only [edgeMatrix_mulVec, id_eq, adjShift, turnedLink_value]

end XuGap

#print axioms XuGap.colourTurn_matrix
#print axioms XuGap.turnedBox_transverse
#print axioms XuGap.turnedBox_square
#print axioms XuGap.turnedLink_value
#print axioms XuGap.turnedShift_value
