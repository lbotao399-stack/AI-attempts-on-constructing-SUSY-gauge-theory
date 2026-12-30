import XuGap.CellsLeafInput
import XuGap.FilledLattice
import Mathlib.Data.List.OfFn

/-!
# List words, with their original order and scalar
-/

noncomputable section
open LatticeGap GoT LatticeDag.BoundsSplit MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.CommonOS
namespace XuGap.Filled

variable {tr : Trajectory} (R : Renormalization tr)
  (z : ℕ → ℕ → Label → Test → ℂ) (i N : ℕ) (w : Word)

def labels : Fin w.length → Label := fun j => (w.get j).1

def tests : Fin w.length → Test := fun j => (w.get j).2

def shifts : Fin w.length → ℂ := fun j => z i N (labels w j) (tests w j)

theorem ordered_list (U : Config (tr.size i N)) :
    wordObs R z i N w U =
      productRead (shifted R i N (labels w) (tests w) (shifts z i N w)) U := by
  unfold wordObs productRead
  rw [← List.ofFn_getElem_eq_map]
  rfl

theorem word_integral :
    wordInt R z i N w = numerator R i N (labels w) (tests w) (shifts z i N w) := by
  unfold wordInt numerator integrand
  simp only [ordered_list]

#print axioms XuGap.Filled.labels
#print axioms XuGap.Filled.tests
#print axioms XuGap.Filled.shifts
#print axioms XuGap.Filled.ordered_list
#print axioms XuGap.Filled.word_integral

end XuGap.Filled
