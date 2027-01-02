import Su2Network.Slack

/-! The Majorana overlap variation uses the full sign function. The radius is uniform on any compact mass interval starting at zero. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Network
open XuGap.Su2Construction.Scalar
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

def polarCost (s : ℝ) :=
  (wilsonCost s * (1 + slotCost s * 2048) + 9 * slotCost s * radicalCost s) / 16

def diracCost (s M : ℝ) := (1+M) * (slotCost s * polarCost s) / 2

theorem polarCost_pos {s : ℝ} (hs : 0 < s) : 0 < polarCost s := by
  have ha := cost_pos hs
  have hb := radicalCost_pos hs
  have hc := wilsonCost_pos hs
  unfold polarCost
  positivity

theorem diracCost_pos {s M : ℝ} (hs : 0 < s) (hm : 0 ≤ M) : 0 < diracCost s M := by
  have ha := cost_pos hs
  have hb := polarCost_pos hs
  unfold diracCost
  positivity

structure Small (d : Window) (M : ℝ) : Prop where
  tilt : 2*d.rate ≤ width M
  chart : 6*d.radius ≤ width M
  link : chargeRate d.rate * d.radius ≤ 1/2
  hop : wilsonCost d.rate * d.radius ≤ 1
  slack : 4096 * slotCost d.rate * (slackCost d.rate * d.radius) ≤ 1
  root : radicalCost d.rate * d.radius ≤ 1

variable [NeZero n] {d : Window} {β m M : ℝ} {U : Config n}

theorem polarity_rows (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (hM : 0 ≤ M) (hd : Small d M) :
    FineRows d (fun u => polarity (wilson (move U u)) - polarity (wilsonH U))
      (polarCost d.rate * d.radius) := by
  have ht : 2*d.rate ≤ 1/16384 := (hd.tilt.trans (width_small hM)).trans (by norm_num)
  have hc := cost_pos d.rate_pos
  have ha := binomial_base hc.le (base_slack h ht)
    ((sharp_slack h).trans (by norm_num))
  have hg := radical_rows h ht hd.link hd.hop hd.slack (hd.chart.trans (width_small hM))
  have hh := change_product (base_H h ht) ha (wilson_rows U hd.link) hg
  refine ((hh.scale (1/16:ℂ)).congr ?_).mono ?_
  · intro u _
    simp only [polarity,radical,smul_sub,smul_mul_assoc]
  rw [show ‖(1/16:ℂ)‖=1/16 by norm_num]
  have hp := mul_le_mul_of_nonneg_left hd.root
    (mul_nonneg (wilsonCost_pos d.rate_pos).le d.radius_pos.le)
  unfold polarCost
  linarith

theorem dirac_rows (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (hm : 0 ≤ m) (hM : m ≤ M) (hd : Small d M) :
    FineRows d (fun u => dirac m (wilson (move U u)) - massive U m)
      (diracCost d.rate M * d.radius) := by
  have hp := (chiral_rows d).mul (polarity_rows h (hm.trans hM) hd)
  refine (((hp.scale (1/2:ℂ)).scale ((1-m:ℝ):ℂ)).congr ?_).mono ?_
  · intro u _
    rw [← actual_dirac,dirac,dirac,add_sub_add_left_eq_sub,← smul_sub,
      ← smul_sub,add_sub_add_left_eq_sub,← mul_sub]
  rw [Complex.norm_real,Real.norm_eq_abs,show ‖(1/2:ℂ)‖=1/2 by norm_num]
  have he : |1-m| ≤ 1+M := by rw [abs_le]; constructor <;> linarith
  have ha := cost_pos d.rate_pos
  have hb := polarCost_pos d.rate_pos
  have hr := d.radius_pos
  exact (mul_le_mul_of_nonneg_right he (by positivity)).trans_eq (by unfold diracCost; ring)

end XuGap.Su2Construction.Network
end
