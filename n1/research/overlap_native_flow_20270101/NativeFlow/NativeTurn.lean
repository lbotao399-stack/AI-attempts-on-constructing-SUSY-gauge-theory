import NativeFlow.History

/-! The common reference prefix cancels even if its columns were never tested for charge. Only the continuation from q and the initial fit enter. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open VisibleFlow
namespace NativeFlow

variable {tr : Trajectory} {s t i N r q : ℕ}
variable {w : Width} {d : ℕ}
variable (H : History tr w d r q t N)

def History.rotates : Prop :=
  startTest H.initial ∧ Samples H.after ∧ spinTest H.terminal d

theorem History.filtration (b : degreeTest H.terminal d) (v : Label) (γ : List (Fin 4)) :
    H.native v γ ∈ LatticeGap.polyDim (d - 2 * γ.length) := by
  rw [H.value]
  exact out_dim b _ _

theorem History.input (k : startTest H.initial) {v : Label}
    (e : WeightTurn.PureWeight d v) :
    H.fit (lQuarter v) = action quarter Unit d (H.fit v) := pure_turn k e

theorem History.symmetry (h : H.rotates) {v : Label} (p : WeightTurn.PureWeight d v)
    (γ : List (Fin 4)) :
    rawQuarter (H.native v γ) = H.native (lQuarter v) γ := by
  rw [H.value,H.value,H.input h.1 p,h.2.1.inverse,
    ← map_smul (action quarter Unit d),out_spin h.2.2]

end NativeFlow

#print axioms NativeFlow.History.filtration
#print axioms NativeFlow.History.input
#print axioms NativeFlow.History.symmetry
