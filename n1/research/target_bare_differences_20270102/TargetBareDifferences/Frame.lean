import TargetBareDifferences.Address
import TargetReconstruction.Bare.Turned

/-! Frames include the original right angles and the time flip. -/

namespace TargetBareDifferences
noncomputable section
open Matrix Paper TargetReconstruction

abbrev Mat := BareTurned.Mat
abbrev Edge := Point × Fin 4

structure Frame (M : Mat) where
  perm : Equiv.Perm (Fin 4)
  sign : Fin 4 → ℤ
  unit : ∀ i, sign i = 1 ∨ sign i = -1
  entry : ∀ l i, M l i = if l = perm i then sign i else 0
  post : M * Mᵀ = 1
  pre : Mᵀ * M = 1

theorem from_turn {A B : SL2} {M : Mat} (hr : RightAngle A B)
    (ht : Turns A B (M.map Int.cast)) : Nonempty (Frame M) := by
  obtain ⟨p, q, σ, s, u, w⟩ := angleEntries A B M hr ht
  exact ⟨⟨σ, s, u, w, p, q⟩⟩

def reflected : Frame flipMatrix where
  perm := Equiv.refl _
  sign i := if i = 3 then -1 else 1
  unit := by intro i; split <;> simp
  entry := by
    intro l i
    by_cases h : l = i
    · subst l; simp [flipMatrix]
    · simp [flipMatrix, h]
  post := by decide
  pre := by decide

variable {M : Mat}

theorem fixed_col (g : Frame M) (i : Fin 4) : M.col i = Pi.single (g.perm i) (g.sign i) := by
  funext l
  exact (g.entry l i).trans (by simp [Pi.single_apply])

theorem basis_step (g : Frame M) (i : Fin 4) :
    M *ᵥ (Pi.single i 1 : Point) = Pi.single (g.perm i) (g.sign i) := by
  rw [mulVec_single_one, fixed_col g]

def rotateAxis (g : Frame M) : Equiv.Perm Axis where
  toFun a := (g.perm a.1, if g.sign a.1 = 1 then a.2 else !a.2)
  invFun a := (g.perm.symm a.1, if g.sign (g.perm.symm a.1) = 1 then a.2 else !a.2)
  left_inv := by rintro ⟨i,b⟩; simp; split <;> simp_all
  right_inv := by rintro ⟨i,b⟩; simp; split <;> simp_all

theorem move_digit (g : Frame M) (a : Axis) : disp (rotateAxis g a) = M *ᵥ disp a := by
  obtain ⟨i, b⟩ := a
  have neg (j : Fin 4) : (Pi.single j (-1) : Point) = -Pi.single j 1 := by
    funext k; simp [Pi.single_apply]; split <;> simp
  cases b <;> rcases g.unit i with h | h <;>
    simp [disp, rotateAxis, h, neg, mulVec_neg, basis_step g]

def rotatePath (g : Frame M) : Equiv.Perm Path :=
  Equiv.listEquivOfEquiv (rotateAxis g)

theorem move_address (g : Frame M) (w : Path) :
    address (rotatePath g w) = M *ᵥ address w := by
  induction w with
  | nil => exact (mulVec_zero _).symm
  | cons a w ih =>
    change address (rotateAxis g a :: rotatePath g w) = _
    rw [address, address, move_digit, ih, mulVec_add, mulVec_smul]

end
end TargetBareDifferences

#print axioms TargetBareDifferences.Mat
#print axioms TargetBareDifferences.Edge
#print axioms TargetBareDifferences.Frame
#print axioms TargetBareDifferences.from_turn
#print axioms TargetBareDifferences.reflected
#print axioms TargetBareDifferences.fixed_col
#print axioms TargetBareDifferences.basis_step
#print axioms TargetBareDifferences.rotateAxis
#print axioms TargetBareDifferences.move_digit
#print axioms TargetBareDifferences.rotatePath
#print axioms TargetBareDifferences.move_address
