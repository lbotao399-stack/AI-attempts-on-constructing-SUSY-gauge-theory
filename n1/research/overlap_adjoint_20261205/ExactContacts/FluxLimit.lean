import ExactContacts.FluxRough
import ExactContacts.RunningShell

/-! # Vanishing rough fraction on moving windows and shrinking thresholds -/

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open MeasureTheory Filter Topology
open LatticeGap LatticeGap.Xi LatticeMove LatticeDag.Exchange
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.NativePTransitions947 XuGap.NativePTransitionCocycle947
open XuGap.NativePSU2947 XuGap.MagneticGrid
open XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open ExactContacts.Marked ExactContacts.Curvature
namespace ExactContacts.FluxShift

variable {n : ℕ} [NeZero n]

theorem vanishing (b : ℕ → Geometry) (P : ℕ → Bool) (β t : ℕ → ℝ)
    (s : ∀ m, Finset (Site (b m).n))
    (h : Tendsto (fun m => (b m).n) atTop atTop)
    (l : ∀ᶠ m in atTop, 1 ≤ β m) (u : ∀ᶠ m in atTop, β m ≤ ((b m).n:ℝ)^2)
    (p : ∀ᶠ m in atTop, 0 < t m)
    (e : Tendsto (fun m => ((s m).card:ℝ) / (β m * (t m)^2)) atTop (𝓝 0)) :
    Tendsto (fun m => (∫ A in rough (P m) (s m) (t m),
      Curvature.weight (P m) (β m) A ∂linkMeasure (b m).n) / mass (P m) (b m).n (β m))
        atTop (𝓝 0) := by
  obtain ⟨C,_,K,q⟩ := rough_bound
  have a := e.const_mul C
  rw [mul_zero] at a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds a ?_ ?_
  · filter_upwards [l] with m g
    exact div_nonneg (integral_nonneg (Curvature.weight_nonneg _ _))
      (Curvature.positive (b m) (P m) (zero_le_one.trans g)).le
  filter_upwards [h.eventually_ge_atTop K,l,u,p] with m r g y z
  exact q (b m) r (β m) g y (P m) (s m) (t m) z

theorem bounded_window (β : ℕ → ℝ) (l : Tendsto β atTop atTop)
    (k : ℕ → ℕ) {K : ℕ} (r : ∀ᶠ m in atTop, k m ≤ K) {t : ℝ} (p : 0 < t) :
    Tendsto (fun m => (k m:ℝ) / (β m * t^2)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((l.atTop_mul_const (pow_pos p 2)).const_div_atTop (K:ℝ)) ?_ ?_
  · filter_upwards [l.eventually_gt_atTop 0] with m y
    exact div_nonneg (Nat.cast_nonneg _) (by positivity)
  filter_upwards [l.eventually_gt_atTop 0,r] with m y h
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

end ExactContacts.FluxShift
