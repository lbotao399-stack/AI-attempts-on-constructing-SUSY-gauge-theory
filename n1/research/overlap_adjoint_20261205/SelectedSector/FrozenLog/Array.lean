import FrozenLog.Unscaled
import AxialCopies.Motion

/-! The rate is chosen before either period, every background and every link. The same neighborhood works for all directions and all crossing copies. -/
namespace XuGap.FrozenLog
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 (chord)
open PatchGap (rot coord)
open HeldChart (link lie logarithm)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff

open PhysicalWindows (Coordinate activeSet)
open AxialCopies (copied center)
open HeldChart (speed left)
open WickJets (priced)
variable {l m N : ℕ} [NeZero l] [NeZero m]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c t D : ℝ} (p : Profile) (U : Config (l*m)) (V : Config m)
    (L : Link m → E →L[ℝ] (Fin 3 → ℝ))

def rate (N : ℕ) (D : ℝ) := HeldChart.rate N (HeldChart.all_controls N).choose D

theorem rate_nn (N : ℕ) (hd : 0 ≤ D) : 0 ≤ rate N D :=
  HeldChart.nonnegative (HeldChart.all_controls N).choose_spec.1 hd

theorem velocities (ht : 0 ≤ t) (lt : t ≤ 1) (hd : 0 ≤ D) (le : ∀ i, ‖L i‖ ≤ D) :
    ∀ᶠ w in 𝓝 (0:E), ∀ e : Link (l*m),
      speed N w t (rate N D)
        (fun v => fundamental (copied l (center l) (left L V t v) e)) := by
  simp_rw [AxialCopies.commute]
  exact HeldChart.left_rate _ _ ht lt hd (AxialCopies.norm_directions L hd le)
    (HeldChart.all_controls N).choose_spec.1 (HeldChart.all_controls N).choose_spec.2

def offset (c t : ℝ) (w : E) (j : Coordinate (l*m)) :=
  relative p c t (U j.1) (copied l (center l) (left L V t w) j.1) j.2

theorem centre (c t : ℝ) (j : Coordinate (l*m)) :
    offset p U V L c t 0 j = relative p c t (U j.1) (copied l (center l) V j.1) j.2 := by
  rw [offset,HeldChart.left_center]

theorem prices (N : ℕ) (hc : 0 < c) (ht : 0 < t) (lt : t ≤ 1)
    (hd : 0 ≤ D) (le : ∀ i, ‖L i‖ ≤ D) :
    ∀ᶠ w in 𝓝 (0:E), ∀ j, priced N w (slope N * rate N D) (t*cost p N hc)
      (fun v => offset p U V L c t v j) := by
  filter_upwards [velocities (l := l) (N := N) V L ht.le lt hd le] with w h
  intro j
  exact component (moving p (U := fun _ => U j.1) hc ht lt (rate_nn N hd)
    (static w _ ht.le (rate_nn N hd)) (h j.1)) j.2

end
end XuGap.FrozenLog
#print axioms XuGap.FrozenLog.rate
#print axioms XuGap.FrozenLog.rate_nn
#print axioms XuGap.FrozenLog.velocities
#print axioms XuGap.FrozenLog.offset
#print axioms XuGap.FrozenLog.centre
#print axioms XuGap.FrozenLog.prices
