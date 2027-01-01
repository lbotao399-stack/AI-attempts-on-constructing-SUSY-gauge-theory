import XuGap.TimeFrequency
import XuGap.TimeWindow

/-!
# Splitting one high transfer into its two signs

Both half shells are smooth because the annulus misses zero.
No joint spectral measure for a product of fields is used.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

def timeCut : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩

def timeLow : TimeTest := timeInverse (timeWindow timeCut)

theorem timeLow_freq (z : ℝ) : timeFreq timeLow z = (timeCut z : ℂ) :=
  timeInverse_freq (timeWindow timeCut) z

theorem timeCut_one {z : ℝ} (hz : |z| ≤ 1) : timeCut z = 1 :=
  timeCut.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact hz)

theorem timeCut_zero {z : ℝ} (hz : 2 ≤ |z|) : timeCut z = 0 :=
  timeCut.zero_of_le_dist (by rw [dist_zero_right, Real.norm_eq_abs]; exact hz)

theorem timeLow_mass : (∫ t, timeLow t) = 1 := by
  simpa [timeFreq, timePhase, timeCut_one (show |(0:ℝ)| ≤ 1 by norm_num)]
    using timeLow_freq 0

def timeAnnulus (z : ℝ) : ℂ := (timeCut (z/2) : ℂ) - timeCut z

theorem timeAnnulus_zero {z : ℝ} (hz : |z| ≤ 1) : timeAnnulus z = 0 := by
  have h : |z/2| ≤ 1 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith
  rw [timeAnnulus,timeCut_one h,timeCut_one hz,sub_self]

theorem timeAnnulus_far {z : ℝ} (hz : 4 ≤ |z|) : timeAnnulus z = 0 := by
  have h : 2 ≤ |z/2| := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith
  rw [timeAnnulus,timeCut_zero h,timeCut_zero (show 2 ≤ |z| by linarith),sub_self]

theorem timeAnnulus_smooth : ContDiff ℝ ∞ timeAnnulus := by
  have h := (timeWindow timeCut).smooth ⊤
  exact (h.comp (contDiff_id.div_const 2)).sub h

def positiveAnnulus (z : ℝ) := if 0 < z then timeAnnulus z else 0

theorem positiveAnnulus_smooth : ContDiff ℝ ∞ positiveAnnulus := by
  rw [contDiff_iff_contDiffAt]
  intro z
  rcases lt_trichotomy 0 z with hz | hz | hz
  · refine timeAnnulus_smooth.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hz] with w hw
    exact if_pos hw
  · subst z
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show (-1:ℝ) < 0 by norm_num)
      (show (0:ℝ) < 1 by norm_num)] with w hw
    have h := timeAnnulus_zero (abs_le.mpr ⟨hw.1.le,hw.2.le⟩)
    simp [positiveAnnulus,h]
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hz] with w hw
    exact if_neg (not_lt.mpr (le_of_lt hw))

theorem positiveAnnulus_compact : HasCompactSupport positiveAnnulus := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-4:ℝ)) (b := 4)) ?_
  intro z hz
  by_contra h
  have hw := timeAnnulus_far (le_of_not_ge (mt (abs_le.mp) h))
  exact hz (by simp [positiveAnnulus,hw])

def timeRising := timeInverse (compactTime positiveAnnulus_smooth positiveAnnulus_compact)

def timeFalling := timeDilate timeLow 2 - timeLow - timeRising

theorem timeRising_freq (z : ℝ) : timeFreq timeRising z = positiveAnnulus z :=
  timeInverse_freq _ _

theorem timeFalling_freq (z : ℝ) :
    timeFreq timeFalling z = timeAnnulus z - positiveAnnulus z := by
  rw [timeFalling,timeFreq_sub,timeFreq_sub,timeDilate_freq timeLow (by norm_num),
    timeLow_freq, timeLow_freq, timeRising_freq]
  rfl

theorem timeRising_zero {K z : ℝ} (hk : 0 < K) (hz : z ≤ K) :
    timeFreq (timeDilate timeRising K) z = 0 := by
  rw [timeDilate_freq _ hk, timeRising_freq,positiveAnnulus]
  split_ifs with h
  · exact timeAnnulus_zero (by rw [abs_of_pos h,div_le_iff₀ hk,one_mul]; exact hz)
  · rfl

theorem timeFalling_zero {K z : ℝ} (hk : 0 < K) (hz : -K ≤ z) :
    timeFreq (timeDilate timeFalling K) z = 0 := by
  rw [timeDilate_freq _ hk, timeFalling_freq,positiveAnnulus]
  split_ifs with h
  · exact sub_self _
  · have he : -(1:ℝ) ≤ z/K := (le_div_iff₀ hk).mpr (by linarith)
    rw [timeAnnulus_zero (abs_le.mpr ⟨he,by linarith⟩),sub_zero]

end XuGap
