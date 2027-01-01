import NativeFlow.History

/-! The reference fit for a pure input is exactly the solution of the retained joint measurements. The cutoff continuation must use the same prefix. -/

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

def History.chart : Chart d :=
  ⟨H.initial,H.before,mesh tr r,mesh_ne tr r,pack H.terminal d,smallUnit tr w q⟩

theorem History.pure {v : Label} (e : WeightTurn.PureWeight d v) :
    H.chart.coefficients v = H.reference v := by
  change atReference H.before (mesh tr r) Unit
    (H.initial.E (smallUnit tr w q) (anchor d v)) = _
  rw [H.initial.pure _ e]
  rfl

theorem History.solve (h : startTest H.initial) {v : Label} (e : WeightTurn.PureWeight d v)
    (y : Rows Field Unit d) :
    H.chart.meets v y ↔ y = H.reference v := by
  rw [VisibleFlow.solve _ ((start_iff _).mp h) e,H.pure e]

theorem History.prolong (h : startTest H.initial) {v : Label} (e : WeightTurn.PureWeight d v)
    (y : Rows Field Unit d) :
    H.chart.meets v y ↔ mesh tr r ^ 4 • flowing (H.before ++ H.after) Unit y =
      flowing H.after Unit (H.fit v) := by
  rw [H.solve h e,same_start_iff _ _ (mesh_ne tr r)]
  rfl

theorem History.underlying (h : startTest H.initial) {v : Label}
    (e : WeightTurn.PureWeight d v) {y : Rows Field Unit d} (b : H.chart.meets v y) :
    H.native v = out tr w N H.terminal d
      ((mesh tr N ^ 4)⁻¹ • (mesh tr r ^ 4 • flowing (H.before ++ H.after) Unit y)) := by
  rw [(H.solve h e y).mp b]
  rfl

end NativeFlow

#print axioms NativeFlow.History.pure
#print axioms NativeFlow.History.solve
#print axioms NativeFlow.History.prolong
#print axioms NativeFlow.History.underlying
