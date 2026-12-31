import TargetReconstruction.Energy.Slope.Average

/-! Port to Lean 4.32 of `n1/research/overlap_energy_selection_20261231/SlopeSelection/Further.lean` (#2368, Guo Shaoyang, assisted by GPT-6.3 Astra).

 The Fatou step of LatticeDag.one_coupling, kept separate from
the choice of periods. Only this final thinning may depend on the coupling. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

open LatticeDag LatticeDag.Energy

variable {X : Model}


theorem bounded_further {I : Set ℝ} {H : ℕ → ℝ → ℝ}
    (mH : ∀ i, AEMeasurable (H i) (volume.restrict I))
    {θ : ℝ} (hθ : 0 < θ) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (deficit : ∀ i, ∫⁻ δ in I, ENNReal.ofReal (Real.exp (θ * H i δ)) ≤ C) (q : ℕ → ℕ) :
    ∀ᵐ δ ∂volume.restrict I, ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ B, ∀ n, H (q (r n)) δ ≤ B := by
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
  filter_upwards [fin] with δ hf
  obtain ⟨M, hM, hM'⟩ := exists_between hf
  obtain ⟨r, hr, hrM⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (by isBoundedDefault) hM)
  refine ⟨r, hr, M.toReal / θ, fun n => ?_⟩
  have h1 : Real.exp (θ * H (q (r n)) δ) ≤ M.toReal := by
    have := ENNReal.toReal_mono hM'.ne (hrM n).le
    rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
  rw [le_div_iff₀ hθ, mul_comm]
  linarith [Real.add_one_le_exp (θ * H (q (r n)) δ)]

end SlopeSelection
