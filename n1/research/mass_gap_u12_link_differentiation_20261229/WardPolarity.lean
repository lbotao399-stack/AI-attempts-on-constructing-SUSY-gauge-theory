import XuGap.WardSeries
import XuGap.ActualU1AdmittedPolarityU01

/-!
# Smooth overlap as a function of the Hermitian Wilson matrix

The open ball contains the entire closed support of the actual gauge
weight. No estimate on the series outside this set is used.
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdmittedPolarityU01
namespace XuGap.Measured

variable {n : ℕ}

theorem smooth_slack : ContDiff ℂ 1 (slack (n := n)) :=
  contDiff_const.sub (contDiff_const.smul (contDiff_id.pow 2))

theorem smooth_polarity {H : Op n} (h : ‖slack H‖ < 1) :
    ContDiffAt ℂ 1 polarity H := by
  have p := (series_analytic (Op n) h).contDiffAt (n := 1)
  exact (contDiffAt_const.smul contDiffAt_id).mul (p.comp H smooth_slack.contDiffAt)

def fromWilson (H : Op n) : Op n := (1/2:ℂ) • (1 + chir * polarity H)

theorem smooth_overlap {H : Op n} (h : ‖slack H‖ < 1) :
    ContDiffAt ℂ 1 fromWilson H :=
  contDiffAt_const.smul (contDiffAt_const.add (contDiffAt_const.mul (smooth_polarity h)))

theorem smooth_real_overlap {H : Op n} (h : ‖slack H‖ < 1) :
    ContDiffAt ℝ 1 fromWilson H :=
  (smooth_overlap h).restrict_scalars ℝ

variable [NeZero n]

theorem link_slack {β : ℝ} {U : Config n} (h : gaugeDensity β U ≠ 0) :
    ‖slack (wilsonH U)‖ ≤ 1023 / 1024 :=
  actual_slack_admitted β U h

theorem smooth_live {β : ℝ} {U : Config n} (h : gaugeDensity β U ≠ 0) :
    ContDiffAt ℝ 1 fromWilson (wilsonH U) :=
  smooth_real_overlap ((link_slack h).trans_lt (by norm_num))

#print axioms XuGap.Measured.smooth_slack
#print axioms XuGap.Measured.smooth_polarity
#print axioms XuGap.Measured.fromWilson
#print axioms XuGap.Measured.smooth_overlap
#print axioms XuGap.Measured.smooth_real_overlap
#print axioms XuGap.Measured.link_slack
#print axioms XuGap.Measured.smooth_live

end XuGap.Measured
