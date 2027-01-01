import NullTwist.Source

/-! Joint ordering on coefficient families. The product here keeps the displayed order of the entries. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open LatticeGap LatticeDag LatticeDag.Ordered LatticeDag.Compact LatticeDag.BoundsSplit
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeCharacter MeasureTheory
open LatticeDag.FieldNodes LatticeDag.Xi PairedWords
open LatticeGap.Xi
open OrderedIndex
open LatticeDag.OneMap LatticeDag.Symmetry
namespace NullTwist

variable (tr : Trajectory) (i N : ℕ) {k : ℕ}
    (f : Fin k → GoT.Test) (F : Fin k → Fam)

def rowList (F : Fin k → Fam) := fun j => read tr i N (F j) (f j)

def word (F : Fin k → Fam) : Insertion (tr.size i N) :=
  MultilinearMap.mkPiAlgebraFin ℂ k _ (rowList tr i N f F)

theorem row_update [DecidableEq (Fin k)] (j : Fin k) (x : Fam) : rowList tr i N f (update F j x) =
    update (rowList tr i N f F) j (read tr i N x (f j)) := by
  funext l
  by_cases e : l = j
  · subst e; simp [rowList]
  · simp [rowList, update_of_ne e]

theorem good_word : word tr i N f F ∈ Compact.Good (tr.size i N) :=
  Compact.good_prod _ (fun _ => good_read tr i N _ _)

theorem word_add [DecidableEq (Fin k)] (j : Fin k) (x y : Fam) :
    word tr i N f (update F j (x + y)) =
    word tr i N f (update F j x) + word tr i N f (update F j y) := by
  simp only [word,row_update,read_add,MultilinearMap.map_update_add]

theorem word_smul [DecidableEq (Fin k)] (j : Fin k) (c : ℂ) (x : Fam) :
    word tr i N f (update F j (c • x)) = c • word tr i N f (update F j x) := by
  simp only [word,row_update,read_smul,MultilinearMap.map_update_smul]

def moment : MultilinearMap ℂ (fun _ : Fin k => Fam) ℂ where
  toFun G := OrderedIndex.average (regulator tr i N) (word tr i N f G)
  map_update_add' G j x y := by
    rw [word_add]
    exact average_add (regulator tr i N) (good_word tr i N f (update G j x))
      (good_word tr i N f (update G j y))
  map_update_smul' G j c x := by
    rw [word_smul, average_smul]
    rfl

theorem moment_eq : moment tr i N f F =
    OrderedIndex.average (regulator tr i N) (word tr i N f F) := rfl

end NullTwist

#print axioms NullTwist.row_update
#print axioms NullTwist.good_word
#print axioms NullTwist.word_add
#print axioms NullTwist.word_smul
#print axioms NullTwist.moment_eq
