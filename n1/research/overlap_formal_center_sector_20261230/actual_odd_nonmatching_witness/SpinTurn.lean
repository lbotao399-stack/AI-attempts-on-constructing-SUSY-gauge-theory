import SpinDefs

/-! An explicit lift of a quarter turn. The intertwiner acts from the
turned frame back to the input frame, hence the order of its two gammas. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.Lat
namespace Actual1655.EvenFlux

def axisMatrix (u : Axis × Bool) : Op SpinIdx :=
  if u.2 then -gammaOp u.1 else gammaOp u.1

def spinTurn (a b : Axis) : Op SpinIdx :=
  Real.sqrt (1/2) • (1 + gammaOp a * gammaOp b)

theorem spin_turn_unit (a b : Axis) (h : a ≠ b) :
    spinTurn a b ∈ unitary (Op SpinIdx) := by
  have e : star (spinTurn a b) * spinTurn a b = 1 := by
    have inv : gammaOp b * gammaOp a * (gammaOp a * gammaOp b) = 1 := by
      rw [← mul_assoc, mul_assoc (gammaOp b) (gammaOp a),gammaOne,mul_one,gammaOne]
    unfold spinTurn
    rw [star_smul,star_trivial,star_add,star_one,star_mul,(gammaAdj a).star_eq,
      (gammaAdj b).star_eq,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← sq,
      Real.sq_sqrt (by norm_num),add_mul,one_mul,mul_add,mul_one,inv,gammaSwap b a h.symm]
    module
  exact ⟨e,mul_eq_one_comm.mp e⟩

theorem spin_turn_even (a b : Axis) : grading * spinTurn a b = spinTurn a b * grading := by
  rw [spinTurn,Matrix.mul_smul,Matrix.smul_mul,mul_add,add_mul,mul_one,one_mul,
    ← mul_assoc,gradingSwap,neg_mul,mul_assoc,gradingSwap,mul_neg,neg_neg,mul_assoc]

theorem spin_turn_left (a b : Axis) :
    gammaOp a * spinTurn a b = spinTurn a b * gammaOp b := by
  rw [spinTurn,Matrix.mul_smul,Matrix.smul_mul,mul_add,add_mul,mul_one,one_mul,
    ← mul_assoc,gammaOne,one_mul,mul_assoc,gammaOne,mul_one,add_comm]

theorem spin_turn_right (a b : Axis) (h : a ≠ b) :
    gammaOp b * spinTurn a b = spinTurn a b * (-gammaOp a) := by
  have x : gammaOp b * (gammaOp a * gammaOp b) = -gammaOp a := by
    rw [← mul_assoc,gammaSwap b a h.symm,neg_mul,mul_assoc,gammaOne,mul_one]
  have y : gammaOp a * gammaOp b * gammaOp a = -gammaOp b := by
    rw [gammaSwap a b h,neg_mul,mul_assoc,gammaOne,mul_one]
  rw [spinTurn,Matrix.mul_smul,Matrix.smul_mul,mul_add,mul_neg,add_mul,mul_one,one_mul,x,y]
  abel_nf

theorem spin_turn_fixed (a b c : Axis) (ha : c ≠ a) (hb : c ≠ b) :
    gammaOp c * spinTurn a b = spinTurn a b * gammaOp c := by
  rw [spinTurn,Matrix.mul_smul,Matrix.smul_mul,mul_add,add_mul,mul_one,one_mul,
    ← mul_assoc,gammaSwap c a ha,neg_mul,mul_assoc,gammaSwap c b hb,mul_neg,neg_neg,mul_assoc]

theorem quarter_lift (a b : Axis) :
    ∃ Y : Op SpinIdx, Y ∈ unitary (Op SpinIdx) ∧
      (∀ u, axisMatrix u * Y = Y * axisMatrix (quarterAxis a b u)) ∧ grading * Y = Y * grading := by
  by_cases h : a = b
  · exact ⟨1,one_mem _,by simp [quarterAxis,h],by simp⟩
  refine ⟨spinTurn a b,spin_turn_unit a b h,?_,spin_turn_even a b⟩
  rintro ⟨c,s⟩
  by_cases ha : c = a
  · subst c
    cases s <;> simp [axisMatrix,quarterAxis,h,spin_turn_left]
  by_cases hb : c = b
  · subst c
    cases s <;> simp [axisMatrix,quarterAxis,h,ha,spin_turn_right a b h]
  cases s <;> simp [axisMatrix,quarterAxis,h,ha,hb,spin_turn_fixed a b c ha hb]

#print axioms spin_turn_unit
#print axioms spin_turn_even
#print axioms spin_turn_left
#print axioms spin_turn_right
#print axioms spin_turn_fixed
#print axioms quarter_lift
end Actual1655.EvenFlux
