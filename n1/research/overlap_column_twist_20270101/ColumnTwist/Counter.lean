import ColumnTwist.Centered
import ColumnTwist.FermionRow

/-! No individual full slot has the eigenvalue of its centred part. The surplus is a nonzero matrix even though the filled bra annihilates it on the far left. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix Matrix.L2OpNorm
open TwistedVacuum
open XuGap.ActualFiniteSU2OverlapU01 PairedWords LatticeCharacter
namespace ColumnTwist

variable {n : ℕ} (r : State (Slot n)) (i : Slot n)

theorem orientation_ne (j : Fin 4) : orientation j ≠ 0 := by
  fin_cases j <;> norm_num [orientation]

theorem surplus_ne : surplus (bitFermions r) i ≠ 0 := by
  rcases i with ⟨x,j,c⟩
  by_cases h : j.val < 2
  · have u := act_ne false (x,j,c)
    simp only [surplus,col,field,spinor,takeD,takeC,h,letter,bitFermions]
    simp [smul_add,← smul_sub,u,Complex.I_ne_zero]
  · have u := act_ne true (x,partner j,c)
    simp only [surplus,col,field,spinor,takeD,takeC,h,letter,bitFermions]
    simp [smul_add,← smul_sub,u,orientation_ne,Complex.I_ne_zero]

theorem full_differs :
    turn (col (bitFermions r) true i) ≠ spinPhase i.2.1 • col (bitFermions r) true i := by
  intro e
  rw [full] at e
  have h : spinPhase i.2.1 ≠ 0 := by unfold spinPhase;split <;> simp
  have v := smul_right_injective _ h e
  let C := col (bitFermions r) false i
  let U := surplus (bitFermions r) i
  have q : C - U = U + C := v.trans (sub_add_cancel _ _).symm
  have z : (2:ℂ) • U = 0 := by
    rw [two_smul]
    calc
      U + U = (U + C) - (C - U) := by abel
      _ = 0 := by rw [q,sub_self]
  exact smul_ne_zero (by norm_num : (2:ℂ) ≠ 0) (surplus_ne r i) z

end ColumnTwist

#print axioms ColumnTwist.orientation_ne
#print axioms ColumnTwist.surplus_ne
#print axioms ColumnTwist.full_differs
