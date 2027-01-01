import ColumnTwist.Power
import PairedWords.RawSlot
import LatticeCharacter.Raw

/-! The two types in the source. A centred slot and the surplus in a full slot transform with opposite phases. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix Matrix.L2OpNorm
open TwistedVacuum
open XuGap.ActualFiniteSU2OverlapU01 PairedWords LatticeCharacter
namespace ColumnTwist

variable {n : ℕ} (r : State (Slot n)) (i : Slot n)

theorem centered :
    turn (col (bitFermions r) false i) =
      spinPhase i.2.1 • col (bitFermions r) false i := by
  rcases i with ⟨x,j,c⟩
  by_cases h : j.val < 2 <;>
    simp only [col,field,spinor,takeD,takeC,spinPhase,h,map_add,map_smul,turn_letter,sign] <;>
    simp [h]
  all_goals module

theorem surplus_phase :
    turn (surplus (bitFermions r) i) =
      -spinPhase i.2.1 • surplus (bitFermions r) i := by
  rcases i with ⟨x,j,c⟩
  by_cases h : j.val < 2 <;>
    simp only [surplus,col,field,spinor,takeD,takeC,spinPhase,h,map_sub,map_add,map_smul,
      turn_letter,sign] <;> simp [h]
  all_goals module

theorem full :
    turn (col (bitFermions r) true i) =
      spinPhase i.2.1 • (col (bitFermions r) false i - surplus (bitFermions r) i) := by
  rw [show col (bitFermions r) true i =
    surplus (bitFermions r) i + col (bitFermions r) false i from (sub_add_cancel _ _).symm,
    map_add,surplus_phase,centered,neg_smul,smul_sub,sub_eq_neg_add]

end ColumnTwist

#print axioms ColumnTwist.centered
#print axioms ColumnTwist.surplus_phase
#print axioms ColumnTwist.full
