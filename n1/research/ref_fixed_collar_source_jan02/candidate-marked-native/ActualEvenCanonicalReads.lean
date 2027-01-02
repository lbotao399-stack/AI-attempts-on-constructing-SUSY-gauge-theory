import ActualEvenMixedStack
import ActualEvenFilmPhaseSplit
import YM.CF.Vp929.Stage.API
/-! Candidate exact canonical scalar and mixed reads on the full even source.
Not natively replayed. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Py.Rate.EvenSource
open YM.CF.Py.Rate YM.CF.Py.SameTag YM.CF.Scree.EvenSource
open Lattice Wilson Finset RG Scree Haro Pastry Fock
open scoped BigOperators Classical
variable {n:Side}
lemma phasePlus_scalar (P:BudgetPoint)(F:RegBudget n)(V:Pane n):
    pane (exponentL P (mixedReadCallback F) V)=pane (exponentL P F V) :=by
  unfold exponentL pane mast
  simp only [map_sum,crumb_sum]
  apply sum_congr rfl
  intro i hi
  unfold numbE
  by_cases h:pingS P.threshold i.val.2 V
  · simp only [Set.indicator_of_mem h]
    change crumb (phasePlus (F i V)).val ∅=_
    rw [plus_coeff_selector]
    simp [phaseWeight]
  · simp [Set.indicator_of_notMem h]

lemma gaugeReadNeutral (P:BudgetPoint)(F:RegBudget n)(q:ℝ):
    gaugeTest q (mixedReadCallback F) P=gaugeTest q F P :=by
  unfold gaugeTest
  congr 1
  funext x
  rw [phasePlus_scalar]

lemma waveReadNeutral (F:RegBudget n)(q:ℝ)(j:ℕ)(M:Male):
    waveTest q (mixedReadCallback F) j M=waveTest q F j M :=by
  unfold waveTest
  rw [mixedReadStack]

lemma warpReadNeutral (F:RegBudget n)(S:Finset (Hub n))(j:ℕ)(M:Male):
    Sour.BondL.mintv S j M (mixedReadCallback F) ↔ Sour.BondL.mintv S j M F :=by
  unfold Sour.BondL.mintv
  rw [mixedReadStack]
end YM.CF.Py.Rate.EvenSource
