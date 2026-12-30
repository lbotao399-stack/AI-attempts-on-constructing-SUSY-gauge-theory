import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# One coupling for all periods

The notes know only for almost every coupling `δ` that the vacuum energy is zero, and only along a chosen sequence of periods.
The same `δ` and the same periods must serve every other leaf. This file proves the choice. It uses measure theory only.

The order is the one of OA `overlap_gap_application_dec27.md` §1. The cutoffs are fixed first. `e i δ` is the energy density
at period `i`, `H i δ` the deficit of the partition function, `S n` a condition that holds for almost every `δ`, for example
"the limit of the partition function at period `n` is not zero".
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace LatticeDag

/-- There is **one** coupling `δ` and **one** increasing sequence of periods such that the energy tends to zero, the deficits are bounded
and all of countably many conditions hold. The hypotheses are bounds in the mean over the interval `I`:
`energy` is (23) and `deficit` is Lemma 6 (a) of OA `overlap_vacuum_energy_zero_dec26.md`. -/
theorem one_coupling {I : Set ℝ} (hI : volume I ≠ 0) {e H : ℕ → ℝ → ℝ}
    (me : ∀ i, AEStronglyMeasurable (e i) (volume.restrict I)) (mH : ∀ i, AEMeasurable (H i) (volume.restrict I))
    (energy : Tendsto (fun i => ∫⁻ δ in I, ‖e i δ‖ₑ) atTop (𝓝 0))
    {θ : ℝ} (hθ : 0 < θ) {C : ℝ≥0∞} (hC : C ≠ ∞) (deficit : ∀ i, ∫⁻ δ in I, ENNReal.ofReal (Real.exp (θ * H i δ)) ≤ C)
    {S : ℕ → ℝ → Prop} (cond : ∀ n, ∀ᵐ δ ∂volume.restrict I, S n δ) (mI : MeasurableSet I) :
    ∃ δ ∈ I, (∀ n, S n δ) ∧ ∃ p : ℕ → ℕ, StrictMono p ∧ Tendsto (fun n => e (p n) δ) atTop (𝓝 0) ∧
      ∃ B, ∀ n, H (p n) δ ≤ B := by
  -- periods along which the energy tends to zero almost everywhere
  have hm : TendstoInMeasure (volume.restrict I) e atTop (fun _ => (0 : ℝ)) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero me aestronglyMeasurable_const ?_
    simpa [eLpNorm_one_eq_lintegral_enorm] using energy
  obtain ⟨q, hq, he⟩ := hm.exists_seq_tendsto_ae
  -- Fatou: the lower limit of the deficits is finite almost everywhere
  let G : ℕ → ℝ → ℝ≥0∞ := fun n δ => ENNReal.ofReal (Real.exp (θ * H (q n) δ))
  have mG : ∀ n, AEMeasurable (G n) (volume.restrict I) := fun n =>
    (Real.measurable_exp.comp_aemeasurable ((mH (q n)).const_mul θ)).ennreal_ofReal
  have fat : ∫⁻ δ in I, liminf (fun n => G n δ) atTop ≤ C :=
    (lintegral_liminf_le' mG).trans (liminf_le_of_le (by isBoundedDefault) fun b hb => by
      obtain ⟨n, hn⟩ := hb.exists
      exact hn.trans (deficit (q n)))
  have fin : ∀ᵐ δ ∂volume.restrict I, liminf (fun n => G n δ) atTop < ∞ := by
    have same : ∀ᵐ δ ∂volume.restrict I, liminf (fun n => (mG n).mk _ δ) atTop = liminf (fun n => G n δ) atTop := by
      filter_upwards [ae_all_iff.2 fun n => (mG n).ae_eq_mk] with δ h
      simp only [h]
    have top := ae_lt_top (Measurable.liminf fun n => (mG n).measurable_mk)
      ((lintegral_congr_ae same).le.trans fat |>.trans_lt hC.lt_top).ne
    filter_upwards [same, top] with δ h1 h2
    rwa [← h1]
  have all := (ae_restrict_mem mI).and ((ae_all_iff.2 cond).and (he.and fin))
  haveI : NeBot (ae (volume.restrict I)) := ae_neBot.2 fun h => hI (Measure.restrict_eq_zero.1 h)
  obtain ⟨δ, hδ, hS, h0, hf⟩ := all.exists
  obtain ⟨M, hM, hM'⟩ := exists_between hf
  obtain ⟨r, hr, hrM⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (by isBoundedDefault) hM)
  refine ⟨δ, hδ, hS, q ∘ r, hq.comp hr, h0.comp hr.tendsto_atTop, M.toReal / θ, fun n => ?_⟩
  have h1 : Real.exp (θ * H (q (r n)) δ) ≤ M.toReal := by
    have := ENNReal.toReal_mono hM'.ne (hrM n).le
    rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
  rw [le_div_iff₀ hθ, mul_comm, Function.comp_apply]
  linarith [Real.add_one_le_exp (θ * H (q (r n)) δ)]

end LatticeDag
