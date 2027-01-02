import Su2Network.Variation

/-! An explicit common radius and exponential rate depend only on the upper mass bound. -/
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

def total (s M : ℝ) :=
  6 / width M + chargeRate s + wilsonCost s + 4096 * slotCost s * slackCost s +
  radicalCost s + cellCost s + avgFee s (treeCost s) + relativeCost s M

theorem total_pos {s M : ℝ} (hs : 0 < s) (hm : 0 ≤ M) : 0 < total s M := by
  have h₀ := width_pos hm
  have h₁ := rate_pos s
  have h₂ := wilsonCost_pos hs
  have h₃ := cost_pos hs
  have h₄ := slackCost_pos hs
  have h₅ := radicalCost_pos hs
  have h₆ := cellCost_pos s
  have h₇ := avgFee_pos s (treeCost_pos s)
  have h₈ := relativeCost_pos hs hm
  unfold total
  positivity

def window (M : ℝ) (hm : 0 ≤ M) : Window where
  rate := width M / 2
  radius := 1 / (2 * total (width M/2) M)
  rate_pos := half_pos (width_pos hm)
  radius_pos := one_div_pos.mpr (mul_pos (by norm_num) (total_pos (half_pos (width_pos hm)) hm))

theorem room_of_total {M : ℝ} (hm : 0 ≤ M) (d : Window) (h : 2*d.rate ≤ width M)
    (ht : total d.rate M * d.radius ≤ 1/2) : Room d M := by
  have hs := d.rate_pos
  have h₀ := width_pos hm
  have h₁ := rate_pos d.rate
  have h₂ := wilsonCost_pos hs
  have h₃ := mul_pos (mul_pos (by norm_num : (0:ℝ) < 4096) (cost_pos hs)) (slackCost_pos hs)
  have h₄ := radicalCost_pos hs
  have h₅ := cellCost_pos d.rate
  have h₆ := avgFee_pos d.rate (treeCost_pos d.rate)
  have h₇ := relativeCost_pos hs hm
  have h₈ := div_pos (by norm_num : (0:ℝ) < 6) h₀
  have bound (a : ℝ) (ha : a ≤ total d.rate M) : a*d.radius ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right ha d.radius_pos.le).trans ht
  have loose (a : ℝ) (ha : a ≤ total d.rate M) := (bound a ha).trans (by norm_num : (1:ℝ)/2 ≤ 1)
  refine ⟨⟨h,?_,bound _ ?_,loose _ ?_,?_,loose _ ?_⟩,loose _ ?_,loose _ ?_,bound _ ?_⟩
  · have hh := loose (6 / width M) (by unfold total; linarith)
    rwa [div_mul_eq_mul_div,div_le_iff₀ h₀,one_mul] at hh
  all_goals try rw [← mul_assoc]; apply loose
  all_goals unfold total; linarith

theorem room (M : ℝ) (hm : 0 ≤ M) : Room (window M hm) M := by
  apply room_of_total hm
  · simp only [window]
    linarith
  simp only [window]
  have h := total_pos (half_pos (width_pos hm)) hm
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

end XuGap.Su2Construction.Network
end
