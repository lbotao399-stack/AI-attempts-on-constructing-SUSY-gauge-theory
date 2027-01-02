import LocalRows.Array
import FrozenLog.Return

/-! A constant Hilbert operator norm on SU(2) gives a common base bound in the matrix row norm. In particular the positive-link motion can be supplied directly in Hilbert norm. -/
namespace XuGap.LocalRows
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open HeldChart (speed)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff
variable {E Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {N : ℕ} {x : E} {t D A B : ℝ} {f : E → Y} {g : E → Z}

variable (ht : 0 ≤ t) (lt : t ≤ 1) (hd : 0 ≤ D)

open PatchGap (value tangent word linear impulse adj)
open PhysicalWindows (Coordinate)
variable {n : ℕ} {V : E → Config n}
    {p : List (Link n × Bool)} {q : Link n × Bool} {z : Coordinate n}

open ActualNativeCurvatureChord851 ActualNativeAdjointPathLipschitz851
open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851

theorem unit (g : SU2) : ‖fundamental g‖ ≤ 2 := by
  refine (FrozenLog.convert_back _).trans ?_
  have e : AxialCopies.norm₂ (fundamental g) = 1 := fund_norm_one _
  rw [e,mul_one]

include ht hd in
theorem frozen (g : SU2) : Jet N x t D 2 (fun _ => fundamental g) :=
  fixed ht hd (by norm_num) (unit _)

theorem moving {u : E → SU2} (a : 1 ≤ A)
    (h : FrozenLog.angular N x t (A*D) u) :
    Jet N x t D (2*A) (fun y => fundamental (u y)) := by
  refine ⟨by linarith,(unit _).trans (by linarith),?_⟩
  rw [mul_assoc]
  exact FrozenLog.from_angular h

theorem smooth_mul : ContDiff ℝ ∞ (fun q : Mat2 × Mat2 => q.1*q.2) :=
  contDiff_fst.mul contDiff_snd

include ht lt hd in
theorem Jet.mul {f g : E → Mat2} (p : Jet N x t D A f) (q : Jet N x t D B g) :
    Jet N x t D (lift N (max A B) smooth_mul) (fun y => f y*g y) :=
  (p.pair ht hd q).post ht lt hd smooth_mul

end
end XuGap.LocalRows
#print axioms XuGap.LocalRows.unit
#print axioms XuGap.LocalRows.frozen
#print axioms XuGap.LocalRows.moving
#print axioms XuGap.LocalRows.smooth_mul
#print axioms XuGap.LocalRows.Jet.mul
