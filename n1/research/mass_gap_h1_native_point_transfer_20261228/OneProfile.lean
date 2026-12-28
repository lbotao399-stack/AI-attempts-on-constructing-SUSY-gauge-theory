import D4Bridge.RelativeScale
import D4Bridge.SameRadius

/-! The same sharp estimate controls both ends when the exponent
is between three halves and six, inclusive. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} (A : PointForm S.resolution.pieces)

theorem small_rate {d r : ℝ} (hd : 3/2 ≤ d) (hr : 0 < r) (hu : r ≤ 1) :
    (r^2)^(d-1) ≤ r := by
  rw [← Real.rpow_natCast_mul hr.le]
  apply (Real.rpow_le_rpow_of_exponent_ge hr hu (show 1 ≤ ((2:ℕ):ℝ)*(d-1) by
    push_cast; linarith)).trans_eq
  exact Real.rpow_one _

theorem large_rate {d s : ℝ} (hd : d ≤ 6) (hs : 1 ≤ s) : s^(d-1) ≤ s^5 := by
  apply (Real.rpow_le_rpow_of_exponent_le hs (show d-1 ≤ ((5:ℕ):ℝ) by
    push_cast; linarith)).trans_eq
  exact Real.rpow_natCast _ _

theorem one_profile {d : ℝ} (hd : 3/2 ≤ d) (hu : d ≤ 6)
    (h : SmallAnnuli A d) (b : SharpAnnuli A d) :
    CofinalRings S dyadicEnergy (rateArray S dyadicEnergy A d) atTop := by
  obtain ⟨K,hK,hb⟩ := sharp_height A (by linarith) h b
  let M := shellCost ringInverse.test
  have hM : 0 ≤ M := shellCost_nonneg _
  refine ⟨max K (M*K),le_max_of_le_left hK,?_⟩
  intro p
  let n : ℕ := 4^p
  have hn : 0 < n := by unfold n; positivity
  have e : (n:ℝ) ≤ 1 + (n:ℝ) := by linarith
  refine ⟨⟨?_,?_⟩,coarse_shift A h p⟩
  · intro r hr hr'
    filter_upwards [hb n hn (r^2) (by positivity)] with i hi
    exact hi.trans (mul_le_mul (mul_le_mul (le_max_left _ _) e (by positivity)
      (le_max_of_le_left hK)) (small_rate hd hr hr') (by positivity)
        (mul_nonneg (le_max_of_le_left hK) (by positivity)))
  · intro s hs
    let D := rateArray S dyadicEnergy A d
    filter_upwards [hb n hn s (by linarith)] with i hi
    have hq := quotient_cost (cut_transfer S dyadicEnergy D dyadic_pos n i).some
      (cut_regular S dyadicEnergy D dyadic_pos n i) s
    apply hq.trans
    apply (mul_le_mul_of_nonneg_left hi hM).trans
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul (mul_le_mul (le_max_right _ _) e (by positivity)
      (le_max_of_le_left hK)) (large_rate hu hs) (Real.rpow_nonneg (by linarith) _)
        (mul_nonneg (le_max_of_le_left hK) (by positivity))

#print axioms XuGap.NativeSchwartz.small_rate
#print axioms XuGap.NativeSchwartz.large_rate
#print axioms XuGap.NativeSchwartz.one_profile
end XuGap.NativeSchwartz
