import PatchGap.Vary

/-! Forward and inverse derivatives have different multiplication order. A reverse letter reads the stored positive link with the generator on the right. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

def value (V : Config n) (e : Link n × Bool) :=
  if e.2 then fundamental (V e.1) else star (fundamental (V e.1))

def tangent (V : Config n) (z : Coordinate n) (e : Link n × Bool) :=
  if e.2 then impulse z e.1 * fundamental (V e.1)
  else -(star (fundamental (V e.1))*impulse z e.1)

theorem exp_at (X : Mat2) : HasDerivAt (fun s : ℝ => exp (s • X)) X 0 := by
  have h := hasDerivAt_exp_smul_const X (0:ℝ)
  rw [zero_smul,exp_zero,one_mul] at h
  exact h

theorem letter_deriv (V : Config n) (z : Coordinate n) (e : Link n × Bool) :
    HasDerivAt (fun s => value (vary V z s) e) (tangent V z e) 0 := by
  by_cases h : e.2 = true
  · simp only [value,tangent,if_pos h,vary_matrix]
    exact (exp_at _).mul_const _
  simp only [value,tangent,if_neg h,inverse_matrix,← mul_neg]
  exact (exp_at _).const_mul _

theorem letter_zero (V : Config n) (z : Coordinate n) (e : Link n × Bool)
    (h : e.1 ≠ z.1) : tangent V z e = 0 := by
  simp [tangent,impulse,h]

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.value
#print axioms XuGap.PatchGap.tangent
#print axioms XuGap.PatchGap.exp_at
#print axioms XuGap.PatchGap.letter_deriv
#print axioms XuGap.PatchGap.letter_zero
