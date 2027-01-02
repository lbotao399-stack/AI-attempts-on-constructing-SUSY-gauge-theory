import LocalRows.Regular

/-! The original delay leaves a closed template ball strictly inside the analytic chart. Its smallest squared mean supplies a positive cutoff independent of period, gauge and placement. -/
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

open PatchGap (Input Bond squared normalize)
variable {S T I : Type} [Fintype S] [Fintype T] [Fintype I] (b : Bond S T I)
    (m : ℕ) (w : ℝ)

def disk := (|w|/(1+|w|))*(b.estimate m).radius

theorem disk_nn : 0 ≤ disk b m w :=
  mul_nonneg (by positivity) (b.estimate m).pos.le

theorem disk_lt : disk b m w < (b.estimate m).radius :=
  mul_lt_of_lt_one_left (b.estimate m).pos ((div_lt_one (by positivity)).mpr (by linarith))

theorem protect_disk :
    ∃ d : ℝ, 0 < d ∧ ∀ p : Input S T I, ‖p‖ ≤ disk b m w → d < squared (b.mean p) := by
  have a : (0:Input S T I) ∈ Metric.closedBall 0 (disk b m w) := by
    simpa using disk_nn b m w
  have c := PatchGap.smooth_squared.continuous.comp b.smooth_mean.continuous
  obtain ⟨z,hz,r⟩ := (isCompact_closedBall (0:Input S T I) (disk b m w)).exists_isMinOn
    ⟨0,a⟩ c.continuousOn
  rw [Metric.mem_closedBall,dist_zero_right] at hz
  have v := ((b.estimate m).neighborhood z (hz.trans_lt (disk_lt b m w))).self_of_nhds.1
  refine ⟨squared (b.mean z)/2,half_pos v,fun p hp => (half_lt_self v).trans_le ?_⟩
  exact r (by rwa [Metric.mem_closedBall,dist_zero_right] : p ∈ Metric.closedBall 0 (disk b m w))

def cutoff := (protect_disk b m w).choose

theorem cutoff_pos : 0 < cutoff b m w := (protect_disk b m w).choose_spec.1

def safe (p : Input S T I) := regular (cutoff b m w) (b.mean p)

theorem smooth_safe : ContDiff ℝ ∞ (safe b m w) :=
  (smooth_regular (cutoff_pos b m w)).comp b.smooth_mean

theorem exact_disk {p : Input S T I} (h : ‖p‖ ≤ disk b m w) :
    ∀ᶠ y in 𝓝 p, b.good y ∧ safe b m w y = normalize (b.mean y) := by
  have a : cutoff b m w < squared (b.mean p) := (protect_disk b m w).choose_spec.2 p h
  have c := PatchGap.smooth_squared.continuous.comp b.smooth_mean.continuous
  filter_upwards [(b.estimate m).neighborhood p (h.trans_lt (disk_lt b m w)),
    (c.tendsto p).eventually (lt_mem_nhds a)] with y hy ey
  exact ⟨hy,regular_eq (cutoff_pos b m w) (le_of_lt ey)⟩

end
end XuGap.LocalRows
#print axioms XuGap.LocalRows.disk
#print axioms XuGap.LocalRows.disk_nn
#print axioms XuGap.LocalRows.disk_lt
#print axioms XuGap.LocalRows.protect_disk
#print axioms XuGap.LocalRows.cutoff
#print axioms XuGap.LocalRows.cutoff_pos
#print axioms XuGap.LocalRows.safe
#print axioms XuGap.LocalRows.smooth_safe
#print axioms XuGap.LocalRows.exact_disk
