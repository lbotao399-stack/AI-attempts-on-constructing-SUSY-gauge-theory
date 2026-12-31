import PatchGap.Letter

/-! Differentiate all occurrences in the literal order, even for paths with repeated visits to the same stored positive link. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

def word (V : Config n) : List (Link n × Bool) → Mat2
  | [] => 1
  | e :: p => value V e * word V p

def linear (V : Config n) (z : Coordinate n) : List (Link n × Bool) → Mat2
  | [] => 0
  | e :: p => tangent V z e * word V p + value V e * linear V z p

theorem word_deriv (V : Config n) (z : Coordinate n) (p : List (Link n × Bool)) :
    HasDerivAt (fun s => word (vary V z s) p) (linear V z p) 0 := by
  induction p with
  | nil => exact hasDerivAt_const 0 (1:Mat2)
  | cons e p ih =>
    have h := (letter_deriv V z e).fun_mul ih
    rw [vary_zero] at h
    exact h

def possible (p : List (Link n × Bool)) := (p.map Prod.fst).toFinset

theorem word_zero (V : Config n) (z : Coordinate n) (p : List (Link n × Bool))
    (ho : z.1 ∉ possible p) : linear V z p = 0 := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    have h : e.1 ≠ z.1 := fun a => ho (by simp [possible,a])
    have b : z.1 ∉ possible p := fun k => ho (by simpa [possible,h.symm] using k)
    rw [linear,letter_zero V z e h,ih b,mul_zero,zero_mul,add_zero]

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.word
#print axioms XuGap.PatchGap.linear
#print axioms XuGap.PatchGap.word_deriv
#print axioms XuGap.PatchGap.possible
#print axioms XuGap.PatchGap.word_zero
