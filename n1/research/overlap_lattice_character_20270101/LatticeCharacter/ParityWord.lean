import LatticeCharacter.Parity
import LatticeDag.Parity

/-! An exact full turn of the graded trace on every finite lattice. There is no separation or large volume limit in this step. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate
open GoT LatticeGap LatticeGap.Xi LatticeDag.Symmetry LatticeDag.FieldNodes
open LatticeDag LatticeDag.Xi LatticeDag.Compact
namespace LatticeCharacter

variable {tr : Trajectory} {R : Renormalization tr}

def act (w : Word Label) : Word Label := w.map fun p => (lQuarter p.1,p.2)

theorem act_tests (w : Word Label) : tests (act w) = tests w := by
  simp [act,tests,Function.comp_def]

theorem act_fn {k : ℕ} (V : Fin k → Label) (f : Fin k → Test) :
    act (List.ofFn fun j => (V j,f j)) =
      List.ofFn fun j => (lQuarter (V j),f j) := by
  simp [act,Function.comp_def]

theorem roll (h : OneMap.Covariant R) (i N : ℕ) (w v : Word Label) :
    corrA R i N (w ++ v) = corrA R i N (v ++ act (act w)) := by
  induction w generalizing v with
  | nil => simp [act]
  | cons p l ih =>
    rw [List.cons_append,OneMap.corrA_cyclic h.par, List.append_assoc, ih]
    simp [act,square]

theorem parity_word (h : OneMap.Covariant R) (i N : ℕ) (w : Word Label) :
    corrA R i N (act (act w)) = corrA R i N w := by
  simpa using (roll h i N w []).symm

end LatticeCharacter

#print axioms LatticeCharacter.act_tests
#print axioms LatticeCharacter.act_fn
#print axioms LatticeCharacter.roll
#print axioms LatticeCharacter.parity_word
