import RkData

/-! A nonnegative L¹ error with vanishing integral vanishes in measure. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace SectorRank
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

theorem to_measure {e : ℕ → Ω → ℝ}
    (a : ∀ n, Integrable (e n) μ) (b : ∀ n ω, 0 ≤ e n ω)
    (l : Tendsto (fun n => ∫ ω, e n ω ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ e atTop (fun _ => 0) := by
  apply tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p := 1)
    one_ne_zero ENNReal.one_ne_top (fun n => (a n).aestronglyMeasurable)
    aestronglyMeasurable_const
  have r := ENNReal.tendsto_ofReal l
  rw [ENNReal.ofReal_zero] at r
  apply r.congr
  intro n
  rw [eLpNorm_one_eq_lintegral_enorm, ofReal_integral_eq_lintegral_ofReal (a n)
    (ae_of_all _ (b n))]
  exact lintegral_congr (fun ω => by simpa only [Pi.sub_apply, sub_zero] using
    (Real.enorm_eq_ofReal (b n ω)).symm)

#print axioms SectorRank.to_measure
end SectorRank
