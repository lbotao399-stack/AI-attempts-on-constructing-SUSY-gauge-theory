import HeatLift

/-!
# The D.6 power estimate simultaneously on all physical energy bands
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}

variable {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b : ℕ}

theorem heat_power {hg : S.cut 0 Ω = Ω} (hc : heatCompatible S R)
    (hm : heatMeasured S Ω Q A) (hs : heatShort hg Q R c) (cp : 0 ≤ c)
    (hb : heatBound S Ω R C p) (hd : δ < p)
    (hx : heatGrowth R B N m) (gap : 4*(N+δ) < (b:ℝ)) :
    ∀ᶠ t in atTop, ∀ K : ℝ, 1 ≤ K → ‖R t K‖ ≤ 2 * Real.exp (-δ*t) * K^(m+b) := by
  by_contra bad
  have fail : ∃ᶠ t in atTop, ∃ K : ℝ, 1 ≤ K ∧ 2 * Real.exp (-δ*t) * K^(m+b) < ‖R t K‖ := by
    unfold Filter.Frequently
    simpa only [not_exists,not_and,not_lt] using bad
  have selected : ∃ᶠ t in atTop, ∃ T, heatSelection R δ (m+b) t T :=
    (fail.and_eventually (heat_select hx gap)).mono (fun _ k => k.2 k.1)
  choose u hu using fun i : ℕ => frequently_atTop.mp selected (i:ℝ)
  choose E hE using fun i => (hu i).2
  exact heat_impossible hc hm hs cp hb hd hE (tendsto_atTop_mono (fun i => (hu i).1)
    tendsto_natCast_atTop_atTop)

omit [CompleteSpace H] in
theorem heat_compress (hc : heatCompatible S R) {t d K : ℝ} (ht : 0 ≤ t)
    (hd : 0 < d) (dk : d ≤ K) : ‖R t d‖ ≤ ‖R t K‖ := by
  have h := (S.cut_band d).contraction
  rw [← hc t ht d K hd dk]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) h).trans
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h)))

omit [CompleteSpace H] in
theorem heat_fixed_band (hc : heatCompatible S R) (hp : 0 < δ)
    (hb : ∀ᶠ t in atTop, ∀ K : ℝ, 1 ≤ K → ‖R t K‖ ≤ 2 * Real.exp (-δ*t) * K^b)
    {d : ℝ} (hd : 0 < d) : Tendsto (fun t => R t d) atTop (𝓝 0) := by
  have z := ((trace_exponential (neg_neg_of_pos hp)).const_mul 2).mul_const ((max 1 d)^b)
  rw [mul_zero,zero_mul] at z
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hb,eventually_ge_atTop 0] with t ht hp'
  exact (heat_compress hc hp' hd (le_max_right 1 d)).trans (ht _ (le_max_left 1 d))

#print axioms XuGap.EnergyUnits.heat_power
#print axioms XuGap.EnergyUnits.heat_compress
#print axioms XuGap.EnergyUnits.heat_fixed_band

end EnergyUnits
end XuGap
