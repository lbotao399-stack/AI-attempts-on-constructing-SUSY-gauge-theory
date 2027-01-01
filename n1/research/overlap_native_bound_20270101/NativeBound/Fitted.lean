import NativeBound.Tests

/-! Pay the fixed start time and the raw homogeneous multiplier before the long interval. -/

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

theorem InputsAt.fitted (a : InputsAt A d) (k : Slot d) :
    Control tr (E := A.live d) fun i N u => ‖(A.run d i N u).weighted.fit (roster d k)‖ := by
  let c := ‖initialFactor tr (A.q d) (A.q d + 2 * A.K d) d‖
  have y := ((Control.fixed tr (E := A.live d) (show (0:ℝ) ≤ 2 by norm_num)).add a.matrix).pow
    (fun _ _ _ => add_nonneg (by norm_num) (matrix_ge _)) (d+1)
  have z := y.mul (a.raw k) (fun _ _ _ => norm_nonneg _)
  refine ((Control.fixed tr (E := A.live d) (show 0 ≤ c from norm_nonneg _)).mul z
    (fun _ _ _ => mul_nonneg (pow_nonneg (add_nonneg (by norm_num) (matrix_ge _)) _)
      (norm_nonneg _))).down ?_
  intro i N u
  exact placed_cost _ (matrix_ge _) (matrix_bound _) _

theorem InputsAt.pure (a : InputsAt A d) {v : Label} (p : WeightTurn.PureWeight d v) :
    Control tr (E := A.live d) fun i N u => ‖(A.run d i N u).weighted.fit v‖ := by
  let x : LevelFlow.Field d := ⟨v,(pure_iff _ _).mp p⟩
  have b := together (E := A.live d) (fun k i N u =>
    ‖(A.run d i N u).weighted.fit (roster d k)‖) (fun k => a.fitted k)
  refine (b.mul (Control.fixed tr (norm_nonneg x)) (fun _ _ _ => norm_nonneg _)).down ?_
  intro i N u
  exact basis_cost ((A.run d i N u).weighted.fit.comp (takeLabel d)) x

end NativeBound

#print axioms NativeBound.InputsAt.fitted
#print axioms NativeBound.InputsAt.pure
