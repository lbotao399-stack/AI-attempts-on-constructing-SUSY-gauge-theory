import ChargeLimit.CrossedConverse
import ChargeLimit.SpatialConverse
import ChargeLimit.RotationTests

/-! Exactness of the comparisons, conditional only on the ordered
envelope. In particular the angular interval and the use of a
countable set of tests impose no further regularity. -/
noncomputable section
open Paper Filter Metric
open scoped Topology
namespace ChargeLimit.Rotation
open Ordered Reconstruction
variable {D : Data} {L : Regulators} {P : ∀ k, Patch k}

theorem recover_charts (hd : Envelope D) (hr : RowChecks D.moment) : SymmetricCharts D := by
  have hi := recover_isotropic hd hr
  intro k
  have hc := eventually_nhdsWithin_iff.mp (recover_crossed hd hr k)
  obtain ⟨r,hr',hh⟩ := Metric.mem_nhds_iff.mp ((recover_fixed hd hr k).and hc)
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hr'
  have hs (θ : ℝ) (hθ : |θ| < width n) : θ ∈ ball (0:ℝ) r := by
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs]
    exact hθ.trans hn
  refine ⟨n,?_⟩
  intro v w hv
  change Compare k n v w at hv
  cases hv with
  | spatial A ha l x hx =>
    rw [value_single]
    exact hi A ha l x hx
  | fixed l θ ht x hx hy =>
    rw [value_single,value_turned,one_mul]
    exact (hh (hs θ ht)).1 l x hx hy
  | crossed l i j hij θ hp ht x hx hy =>
    rw [value_turned,one_mul,value_turned]
    exact (hh (hs θ ((abs_of_pos hp).trans_lt ht))).2 hp i j hij l x hx hy

theorem charts_iff (hd : Envelope D) : SymmetricCharts D ↔ RowChecks D.moment :=
  ⟨fun h => h.angular.rows hd h.isotropic,recover_charts hd⟩

theorem rotation_iff (hs : Sampled P L) : ChartTests L ↔ RowChecks (decoded P L) := by
  rw [chart_tests_iff hs,hs.decoded_eq,charts_iff ((sampled_iff P).mp hs).2]

end ChargeLimit.Rotation
