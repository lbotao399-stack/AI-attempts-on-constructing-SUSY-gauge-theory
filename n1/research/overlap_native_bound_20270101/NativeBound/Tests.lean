import NativeBound.Design
import NativeBound.Control
import NativeBound.Readings
import NativeBound.Chain

/-! Finite tests for one fixed doubled weight. All endpoint envelopes are independent of the period on the active set. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open NativeFlow
namespace NativeBound

open LatticeGap (Factor wordWeight)
open LatticeDag.Symmetry (coeffL)
variable {tr : Trajectory} {s N r q t d i : ℕ} {w : Width}
variable {A : Design tr}

structure InputsAt (A : Design tr) (d : ℕ) : Prop where
  width : Subpower tr (fun N => (A.w.b N : ℝ))
  layers : ∃ C : ℕ → ℝ, Slow tr (fun s => 2 * C s) ∧
    ∀ i N (u : A.live d i N), Checks tr A.w C (A.q d) (A.run d i N u).after
  raw : ∀ k : Slot d, Control tr (E := A.live d) fun i N u =>
    ‖rawRead (A.run d i N u).initial (roster d k)‖
  block : ∀ a b : Menu true d, ∀ k : Slot (level b), Control tr (E := A.live d) fun i N u =>
    ‖readBlock (A.run d i N u).initial a b (basis _ k)‖
  word : ∀ l : List Factor, ∀ n, 0 < n → n ≤ d → ∀ k : Slot n,
    Control tr (E := A.live d) fun i N u =>
      ‖coeffL l ((A.run d i N u).terminal n (basis n k))‖
  degree : ∀ i N (u : A.live d i N), degreeTest (A.run d i N u).terminal d

theorem InputsAt.matrix (a : InputsAt A d) :
    Control tr (E := A.live d) fun i N u => matrixExpense (A.run d i N u).initial := by
  unfold matrixExpense rowExpense
  exact together _ fun j => together _ fun k => together _ fun l => a.block j k l

theorem InputsAt.end_cost (a : InputsAt A d) (l : List Factor) :
    Control tr (E := A.live d) fun i N u => costAt (A.run d i N u).terminal l d := by
  unfold costAt expense
  exact together _ fun j => together _ fun k => a.word l _ (pos j) (small j) k

end NativeBound

#print axioms NativeBound.InputsAt.matrix
#print axioms NativeBound.InputsAt.end_cost
