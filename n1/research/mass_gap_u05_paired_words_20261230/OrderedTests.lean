import PairedWords.Resolve
import PairedWords.Fixed

/-! Continuity and multilinearity of the finite ordered readings, including the scalar. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.ChargeWitness
variable {tr : Trajectory} {k : ℕ}
variable (D : Notes tr) (i N : ℕ) (V : Fin k → Label)

def wordAt (V : Fin k → Label) (f : Fin k → Test) : Word := List.ofFn fun j => (V j, f j)

theorem word_ev (f : Fin k → Test) :
    wordO D.R D.z i N (wordAt V f) =
      ev (tr := massless tr) i N (fun j => atMark D i N (V j) (f j)) := by
  unfold wordO ev
  congr 1
  funext U
  rw [MultilinearMap.mkPiAlgebraFin_apply]
  refine Eq.trans ?_ (map_list_prod (Pi.evalRingHom
    (fun _ : Config ((massless tr).size i N) => Obs ((massless tr).size i N)) U) _).symm
  rw [wordAt,List.map_ofFn,List.map_ofFn]
  rfl

def readingForm (h : Conventions D) : Forms k :=
  (comb (tr := massless tr) i N (parts D i N V) (good_parts D i N V)).compLinearMap
    (pointMap D i N V h)

theorem form_word (h : Conventions D) (f : Fin k → Test) :
    readingForm D i N V h f = wordO D.R D.z i N (wordAt V f) := by
  rw [word_ev]
  exact congrArg (ev (tr := massless tr) i N)
    (funext fun j => (field_formula D i N V j (f j)).symm)

theorem continuous_form (h : Conventions D) (hz : ∀ j, Continuous (D.z i N (V j))) :
    Continuous (readingForm D i N V h) :=
  (multi_continuous (comb (tr := massless tr) i N (parts D i N V)
    (good_parts D i N V))).comp (continuous_pi fun j =>
      (point_cont D i N V j (hz j)).comp (continuous_apply j))

#print axioms PairedWords.wordAt
#print axioms PairedWords.word_ev
#print axioms PairedWords.readingForm
#print axioms PairedWords.form_word
#print axioms PairedWords.continuous_form

end PairedWords
end
