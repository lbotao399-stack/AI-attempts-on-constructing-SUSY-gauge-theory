import LatticeDag.Energy.Family

/-!
# One sequence of periods for almost every coupling

From the conclusion `Result` of `FamilyAnalysis` and the clauses `growth` and `sign` of `Good`: the energies tend to zero in the mean over the couplings, so along one
sequence of periods for almost every coupling, and there the deficits are bounded along a subsequence. The proofs are those of `negative_small`, `mean_energy` (`LatticeDag/Energy.lean`) and `one_coupling` (`LatticeDag/OneCoupling.lean`) in Lean 4.19, with one change: the periods are chosen before the coupling.
[Vacuum energy, Proposition 2 and Theorem 1]
-/

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal
open LatticeDag.Energy

namespace Recon.Select

variable {X : Model} {c : ℕ → ℕ} {e u ϰ H : ℕ → ℝ → ℝ}

/-- The interval of the couplings. -/
abbrev I (X : Model) : Set ℝ := Icc (X.lo + X.C₁) X.hi

/-- For almost every coupling all limits exist. -/
theorem at_ae (g : X.Good) (R : X.Result c e u ϰ H) (i : ℕ) :
    ∀ᵐ δ ∂volume.restrict (I X), δ ∈ Ioo X.lo X.hi ∧ X.At δ i c (H i δ) (Real.exp (-(X.V i * u i δ))) (e i δ) := by
  have f := (finite_singleton X.hi).measure_zero (volume : Measure ℝ)
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (compl_mem_ae_iff.2 f), R.vacuum i, R.ratio i, R.energy i] with δ h1 h2 h3 h4 h5
  exact ⟨⟨by linarith [h1.1, g.C₁], lt_of_le_of_ne h1.2 h2⟩, Real.exp_pos _, h3, h4, h5⟩

/-- The negative part of the energy tends to 0 in the mean. -/
theorem negative_small (g : X.Good) (hc : StrictMono c) (R : X.Result c e u ϰ H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∫ δ in I X, max (-e i δ) 0 ≤ ε := by
  obtain ⟨θ, hθ, C, hC, rare⟩ := R.rare
  obtain ⟨A, hA⟩ := g.growth (θ / 2) (by positivity)
  set A' := max A 1
  have hA' : 0 < A' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set ℓ := X.hi - (X.lo + X.C₁) with hℓd
  have hℓ : 0 < ℓ := sub_pos.2 g.lt
  have lim : Tendsto (fun K : ℝ => A' * Real.exp (-(θ / 2 * K)) * C.toReal) atTop (𝓝 0) := by
    have : Tendsto (fun K : ℝ => Real.exp (-(θ / 2 * K))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < θ / 2))
    simpa using (this.const_mul A').mul_const C.toReal
  obtain ⟨K, hK⟩ := (lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2))).exists
  filter_upwards [g.sign K (ε / (2 * ℓ)) (by positivity)] with i hs
  have mE : AEMeasurable (fun δ => Real.exp (θ * H i δ)) (volume.restrict (I X)) :=
    Real.measurable_exp.comp_aemeasurable ((R.meas i).const_mul θ)
  have fin : ∫⁻ δ in I X, ENNReal.ofReal (Real.exp (θ * H i δ)) < ∞ := (rare i).trans_lt hC.lt_top
  have iE : Integrable (fun δ => Real.exp (θ * H i δ)) (volume.restrict (I X)) :=
    ⟨mE.aestronglyMeasurable, by
      rwa [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => (Real.exp_pos _).le)]⟩
  have bE : ∫ δ in I X, Real.exp (θ * H i δ) ≤ C.toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => (Real.exp_pos _).le) iE.1]
    exact ENNReal.toReal_mono hC (rare i)
  have pt : ∀ᵐ δ ∂volume.restrict (I X),
      max (-e i δ) 0 ≤ ε / (2 * ℓ) + A' * Real.exp (-(θ / 2 * K)) * Real.exp (θ * H i δ) := by
    filter_upwards [at_ae g R i] with δ h
    have h1 := hs δ h.1 c hc _ _ _ h.2
    have h2 := hA i δ h.1 c hc _ _ _ h.2
    have pos : 0 < A' * Real.exp (-(θ / 2 * K)) * Real.exp (θ * H i δ) := by positivity
    have pos' : 0 < ε / (2 * ℓ) := by positivity
    refine max_le ?_ (by linarith)
    rcases le_or_gt (H i δ) K with hk | hk
    · linarith [h1 hk]
    · have e1 : Real.exp (θ / 2 * H i δ) ≤ Real.exp (-(θ / 2 * K)) * Real.exp (θ * H i δ) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.2; nlinarith
      calc -e i δ ≤ A * Real.exp (θ / 2 * H i δ) := (neg_le_abs _).trans h2
        _ ≤ A' * (Real.exp (-(θ / 2 * K)) * Real.exp (θ * H i δ)) :=
          mul_le_mul (le_max_left _ _) e1 (Real.exp_pos _).le hA'.le
        _ ≤ _ := by rw [← mul_assoc]; linarith
  have i1 : Integrable (fun _ : ℝ => ε / (2 * ℓ)) (volume.restrict (I X)) := integrable_const _
  have ineg : Integrable (fun δ => max (-e i δ) 0) (volume.restrict (I X)) :=
    (R.integrable i).1.neg.sup (integrable_zero _ _ _)
  calc ∫ δ in I X, max (-e i δ) 0
      ≤ ∫ δ in I X, (ε / (2 * ℓ) + A' * Real.exp (-(θ / 2 * K)) * Real.exp (θ * H i δ)) :=
        integral_mono_ae ineg (i1.add (iE.const_mul _)) pt
    _ = ε / 2 + A' * Real.exp (-(θ / 2 * K)) * ∫ δ in I X, Real.exp (θ * H i δ) := by
        rw [integral_add i1 (iE.const_mul _), integral_const_mul]
        congr 1
        rw [setIntegral_const, Real.volume_real_Icc_of_le g.lt.le, smul_eq_mul, ← hℓd]
        field_simp
    _ ≤ ε / 2 + A' * Real.exp (-(θ / 2 * K)) * C.toReal := by gcongr
    _ ≤ ε := by linarith

/-- The energy density tends to 0 in the mean over the couplings. [Vacuum energy (23), (24)] -/
theorem mean_energy (g : X.Good) (hc : StrictMono c) (R : X.Result c e u ϰ H) :
    Tendsto (fun i => ∫⁻ δ in I X, ‖e i δ‖ₑ) atTop (𝓝 0) := by
  obtain ⟨a, ha, b, rate⟩ := R.rate
  have l0 : X.lo + X.C₁ ∈ I X := ⟨le_rfl, g.lt.le⟩
  have hb : 0 < b := ha.trans_le ((rate 0 _ l0).1.trans (rate 0 _ l0).2)
  have real : Tendsto (fun i => ∫ δ in I X, ‖e i δ‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [negative_small g hc R (show 0 < a * ε / (8 * b) by positivity),
      R.volume (a * ε / 2) (by positivity)] with i hn hu
    have ie := (R.integrable i).1
    have ineg : Integrable (fun δ => max (-e i δ) 0) (volume.restrict (I X)) := ie.neg.sup (integrable_zero _ _ _)
    have key : a * ∫ δ in I X, ‖e i δ‖ ≤
        (∫ δ in I X, ϰ i δ * e i δ) + 2 * b * ∫ δ in I X, max (-e i δ) 0 := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (R.integrable i).2 (ineg.const_mul _)]
      refine setIntegral_mono_on (ie.norm.const_mul a) ((R.integrable i).2.add (ineg.const_mul _)) measurableSet_Icc
        fun δ hδ => ?_
      obtain ⟨r1, r2⟩ := rate i δ hδ
      simp only [Real.norm_eq_abs]
      rcases le_total 0 (e i δ) with h0 | h0
      · rw [abs_of_nonneg h0, max_eq_right (by linarith)]; nlinarith
      · rw [abs_of_nonpos h0, max_eq_left (by linarith)]; nlinarith
    have s := R.slope i
    have h1 := abs_le.1 (hu X.hi ⟨g.lt.le, le_rfl⟩)
    have h2 := abs_le.1 (hu _ l0)
    have h3 : 2 * b * ∫ δ in I X, max (-e i δ) 0 ≤ a * ε / 4 := by
      calc _ ≤ 2 * b * (a * ε / (8 * b)) := by gcongr
        _ = _ := by field_simp; ring
    have nn : 0 ≤ ∫ δ in I X, ‖e i δ‖ := integral_nonneg fun _ => norm_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg nn]
    have : a * ∫ δ in I X, ‖e i δ‖ < a * ε := by nlinarith [mul_pos ha hε]
    exact lt_of_mul_lt_mul_left this ha.le
  have en : ∀ i, ∫⁻ δ in I X, ‖e i δ‖ₑ = ENNReal.ofReal (∫ δ in I X, ‖e i δ‖) := fun i =>
    (ofReal_integral_norm_eq_lintegral_enorm (R.integrable i).1).symm
  simp only [en]
  simpa using ENNReal.tendsto_ofReal real

/-- One sequence of periods for almost every coupling. Measure theory only. -/
theorem exists_periods {I : Set ℝ} {e H : ℕ → ℝ → ℝ}
    (me : ∀ i, AEStronglyMeasurable (e i) (volume.restrict I)) (mH : ∀ i, AEMeasurable (H i) (volume.restrict I))
    (energy : Tendsto (fun i => ∫⁻ δ in I, ‖e i δ‖ₑ) atTop (𝓝 0))
    {θ : ℝ} (hθ : 0 < θ) {C : ℝ≥0∞} (hC : C ≠ ∞) (deficit : ∀ i, ∫⁻ δ in I, ENNReal.ofReal (Real.exp (θ * H i δ)) ≤ C) :
    ∃ q : ℕ → ℕ, StrictMono q ∧ ∀ᵐ δ ∂volume.restrict I, Tendsto (fun n => e (q n) δ) atTop (𝓝 0) ∧
      ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ B : ℝ, ∀ n, H (q (s n)) δ ≤ B := by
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
  refine ⟨q, hq, ?_⟩
  filter_upwards [he, fin] with δ h0 hf
  obtain ⟨M, hM, hM'⟩ := exists_between hf
  obtain ⟨s, hs, hsM⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (by isBoundedDefault) hM)
  refine ⟨h0, s, hs, M.toReal / θ, fun n => ?_⟩
  have h1 : Real.exp (θ * H (q (s n)) δ) ≤ M.toReal := by
    have := ENNReal.toReal_mono hM'.ne (hsM n).le
    rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
  rw [le_div_iff₀ hθ, mul_comm]
  linarith [Real.add_one_le_exp (θ * H (q (s n)) δ)]

/-- **The selection from the two closed statements of analysis.** -/
theorem selection_of (am : AnalyticMoment) (fa : FamilyAnalysis) (X : Model) (g : X.Good) : ∃ c q : ℕ → ℕ, StrictMono c ∧ StrictMono q ∧
    ∃ H r e : ℕ → ℝ → ℝ, ∀ᵐ δ : ℝ ∂volume.restrict (Icc (X.lo + X.C₁) X.hi), (∀ i, X.At δ i c (H i δ) (r i δ) (e i δ)) ∧
      Tendsto (fun n => e (q n) δ) atTop (𝓝 0) ∧ ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ B : ℝ, ∀ n, H (q (s n)) δ ≤ B := by
  obtain ⟨c, hc, e, u, ϰ, H, R⟩ := fa am X g
  obtain ⟨θ, hθ, C, hC, rare⟩ := R.rare
  obtain ⟨q, hq, h⟩ := exists_periods (fun i => (R.integrable i).1.1) R.meas (mean_energy g hc R) hθ hC rare
  refine ⟨c, q, hc, hq, H, fun i δ => Real.exp (-(X.V i * u i δ)), e, ?_⟩
  filter_upwards [ae_all_iff.2 (at_ae g R), h] with δ h1 h2
  exact ⟨fun i => (h1 i).2, h2⟩

end Recon.Select
