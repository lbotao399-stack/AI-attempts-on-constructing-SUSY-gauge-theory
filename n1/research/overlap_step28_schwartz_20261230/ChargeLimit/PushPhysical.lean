import ChargeLimit.PushBreaking
import ChargeLimit.EquationLiteral

/-! The action term equals the actual coarse derivative minus the derivative
of the external source. A separated literal word kills only the latter. -/

noncomputable section
open Paper MeasureTheory Filter Set Module
open scoped Topology
namespace ChargeLimit.Push
open Equation
variable {N : ℕ+} {r : Bool} {e : Edge N} {a : Fin 3}

variable (r : Bool) (cut : Lattice N) (w : Weight N) (e : Edge N) (a : Fin 3)
variable {O A : Mark N} {V : GaugeField N}

lemma recover_slope {A : Coarse N} {Y : Grassmann N} (h : Slope (fun t => A (turn r e a t V)) Y) :
    Equation.diff r e a A V = Y := by
  let b := finBasis ℂ (Grassmann N)
  have k (j) : _root_.deriv
      (fun t => b.coord j (A (Equation.mirror r (turnLink e a t (Equation.mirror r V))))) 0 = b.coord j Y :=
    (h (b.coord j)).deriv
  change (∑ j, _root_.deriv
    (fun t => b.coord j (A (Equation.mirror r (turnLink e a t (Equation.mirror r V))))) 0 • b j) = Y
  simp only [k]
  exact b.sum_repr Y

variable {w} (hw : Smooth fun U => (w.density U : ℂ))

include hw in
theorem differentiate (ho : Smooth O) (V : GaugeField N) :
    P r cut w e a O V = Equation.diff r e a (F cut w O) V -
      G cut V * W w (markDiff r e a O) V := by
  rw [recover_slope r e a (coarse_deriv r cut e a hw ho V),add_sub_cancel_left]

include hw in
theorem fixed (ho : Smooth O) (h : ∀ t U, O (flow r e a t U) = O U) (V : GaugeField N) :
    P r cut w e a O V = Equation.diff r e a (F cut w O) V := by
  have k : markDiff r e a O = fun _ => 0 := funext fun U =>
    diff_zero ho (fun t => h t U)
  rw [differentiate r cut e a hw ho V,k]
  have z : W w (fun _ => 0) V = 0 := by simp [W,weight,mean,sumHaar]
  rw [z,mul_zero,sub_zero]

open ChargeLimit.Finite

include hw in
theorem separated {k : ℕ} (Z : MatrixZ) (l : Fin k → Paper.Field)
    (x : Lattice N) (y : Fin k → Lattice N) (h : r = true ∨ ∀ j, x ≠ y j)
    (i : Fin 4) (V : GaugeField N) :
    P r cut w (coarse r x i) a (letters Z l y) V =
      Equation.diff r (coarse r x i) a (F cut w (letters Z l y)) V :=
  fixed r cut (coarse r x i) a hw (LatticeWard.smooth_letters Z l y)
    (letters_fixed Z l x y r h i a) V

end ChargeLimit.Push
