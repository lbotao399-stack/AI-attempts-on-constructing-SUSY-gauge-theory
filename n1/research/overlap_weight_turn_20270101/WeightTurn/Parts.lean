import WeightTurn.Quotient
import WeightTurn.Character
import WeightTurn.Axes

/-! Exact weight components preserve the axial phase, all antilinear coordinate reflections and plane quarter turns. The inversion formula descends to the entire label space. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter Recon.Quarter
namespace WeightTurn

theorem piece_piece (j m : ℕ) (P : Raw) :
    piece m (piece j P) = if j = m then piece j P else 0 :=
  eigen_pick (spectral j P) _

theorem part_part (j m : ℕ) (V : Label) :
    part m (part j V) = if j = m then part j V else 0 := by
  obtain ⟨P,e⟩ := exists_raw V
  have u := at_rep j e
  apply Subtype.ext
  rw [at_rep m u, piece_piece]
  split
  · exact u.symm
  · rw [map_zero];rfl

theorem phase_part (m : ℕ) (V : Label) :
    part m (lQuarter V) = lQuarter (part m V) := by
  obtain ⟨P,p⟩ := exists_raw V
  apply Subtype.ext
  rw [at_rep m (lQuarter_mk _ _ p), lQuarter_mk _ _ (at_rep m p), axial]

theorem parity_part (m : ℕ) (V : Label) :
    part m (lpar V) = lpar (part m V) := by
  rw [← LatticeCharacter.square, phase_part,phase_part,LatticeCharacter.square]

theorem reflection_part (m : ℕ) (a : Fin 4) (V : Label) :
    part m (lrefl a V) = lrefl a (part m V) := by
  obtain ⟨P,p⟩ := exists_raw V
  apply Subtype.ext
  rw [at_rep m (lrefl_mk _ _ _ p), lrefl_mk _ _ _ (at_rep m p), reflect]

theorem rotate_part (m : ℕ) (a b : Fin 4) (V : Label) :
    part m (lquarter a b V) = lquarter a b (part m V) := by
  obtain ⟨P,p⟩ := exists_raw V
  apply Subtype.ext
  rw [at_rep m (lquarter_mk _ _ _ _ p), lquarter_mk _ _ _ _ (at_rep m p), spatial]

theorem inverse_part (m : ℕ) (V : Label) :
    part m (liftAll V) = liftAll (part m V) := by
  simp only [liftAll,Module.End.mul_apply,rotate_part]

theorem grade_label (m : ℕ) (V : Label) :
    liftAll (part m V) = Complex.I^m • lQuarter (part m V) := by
  obtain ⟨P,p⟩ := exists_raw V
  have a := at_rep m p
  apply Subtype.ext
  rw [lift_all_mk _ _ a,Submodule.coe_smul,lQuarter_mk _ _ a,grade,map_smul]

end WeightTurn

#print axioms WeightTurn.piece_piece
#print axioms WeightTurn.part_part
#print axioms WeightTurn.phase_part
#print axioms WeightTurn.parity_part
#print axioms WeightTurn.reflection_part
#print axioms WeightTurn.rotate_part
#print axioms WeightTurn.inverse_part
#print axioms WeightTurn.grade_label
