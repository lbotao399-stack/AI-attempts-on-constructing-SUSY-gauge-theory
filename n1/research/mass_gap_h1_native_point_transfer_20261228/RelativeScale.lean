import D4Bridge.RelativeRings

/-! Measure the sharp gain only at outer height one. A fixed larger
height changes the relative scale by a constant, before any limit. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} (A : PointForm S.resolution.pieces)

theorem rescale_power {d e n s : ℝ} (he : 0 < e) (hn : 0 < n) (hs : 0 < s) :
    (s/n)^(d-1) * (e*n)^d = n * s^(d-1) * e^d := by
  have h : n^d = n^(d-1) * n := by
    conv => lhs; rw [show d = d-1+1 by ring]
    rw [Real.rpow_add hn,Real.rpow_one]
  rw [Real.div_rpow hs.le hn.le,Real.mul_rpow he.le hn.le,h]
  have u := Real.rpow_pos_of_pos hn (d-1)
  field_simp
  ring

theorem dyadic_height (n : ℕ) (hn : 0 < n) :
    Tendsto (fun i => dyadicEnergy i * n) atTop (𝓝[>] (0:ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun i => ?_⟩
  · simpa only [zero_mul,Function.comp_id] using (dyadic_zero id strictMono_id).mul_const (n:ℝ)
  · exact mul_pos (dyadic_pos _) (Nat.cast_pos.mpr hn)

theorem sharp_height {d : ℝ} (hd : 1 ≤ d) (h : SmallAnnuli A d) (b : SharpAnnuli A d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 0 < n → ∀ s : ℝ, 0 < s → ∀ᶠ i in atTop,
      ‖shellRead centerRing.test s (cutOrbit S dyadicEnergy
        (rateArray S dyadicEnergy A d) n i)‖ ≤ K*n*s^(d-1) := by
  obtain ⟨K,hK,hb⟩ := relative_sharp A hd h b
  refine ⟨K,hK,?_⟩
  intro n hn s hs
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  filter_upwards [(dyadic_height n hn).eventually (hb (s/n) (by positivity))] with i hi
  have he := dyadic_pos i
  have eq : s / n * (dyadicEnergy i * n) = s * dyadicEnergy i := by
    field_simp
    ring
  rw [transfer_units_norm _ _ _ _ _ _ _ he,div_le_iff₀ (by positivity : 0 < dyadicEnergy i ^ d)]
  rw [relativeRing,eq,div_le_iff₀ (by positivity : 0 < (dyadicEnergy i * n) ^ d)] at hi
  exact hi.trans_eq (by
    rw [mul_assoc K,rescale_power he n0 hs]
    ring)

#print axioms XuGap.NativeSchwartz.rescale_power
#print axioms XuGap.NativeSchwartz.dyadic_height
#print axioms XuGap.NativeSchwartz.sharp_height
end XuGap.NativeSchwartz
