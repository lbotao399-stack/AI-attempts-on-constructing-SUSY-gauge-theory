import LatticeDag.Energy

/-!
# A full measure set of good couplings

Adapted from LatticeDag.one_coupling and Energy.choice_of_leaves.
Use the conull set before extracting a single member. The cutoff
sequence of Boxes stays fixed over the whole interval. The period
subsequence used to bound the deficits may depend on the coupling.
-/

noncomputable section
open scoped Topology SchwartzMap InnerProductSpace ENNReal
open MeasureTheory Filter Set GoT GoT.Theory LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.FieldNodes LatticeDag.BoundsSplit LatticeDag.Xi

namespace SectorGap

theorem ae_coupling {I : Set ℝ} {e H : ℕ → ℝ → ℝ}
    (me : ∀ i, AEStronglyMeasurable (e i) (volume.restrict I)) (mH : ∀ i, AEMeasurable (H i) (volume.restrict I))
    (energy : Tendsto (fun i => ∫⁻ δ in I, ‖e i δ‖ₑ) atTop (𝓝 0))
    {θ : ℝ} (hθ : 0 < θ) {C : ℝ≥0∞} (hC : C ≠ ∞) (deficit : ∀ i, ∫⁻ δ in I, ENNReal.ofReal (Real.exp (θ * H i δ)) ≤ C)
    {S : ℕ → ℝ → Prop} (cond : ∀ n, ∀ᵐ δ ∂volume.restrict I, S n δ) (mI : MeasurableSet I) :
    ∀ᵐ δ ∂volume.restrict I, δ ∈ I ∧ (∀ n, S n δ) ∧ ∃ p : ℕ → ℕ, StrictMono p ∧ Tendsto (fun n => e (p n) δ) atTop (𝓝 0) ∧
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
  filter_upwards [all] with δ h
  obtain ⟨hδ, hS, h0, hf⟩ := h
  obtain ⟨M, hM, hM'⟩ := exists_between hf
  obtain ⟨r, hr, hrM⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (by isBoundedDefault) hM)
  refine ⟨hδ, hS, q ∘ r, hq.comp hr, h0.comp hr.tendsto_atTop, M.toReal / θ, fun n => ?_⟩
  have h1 : Real.exp (θ * H (q (r n)) δ) ≤ M.toReal := by
    have := ENNReal.toReal_mono hM'.ne (hrM n).le
    rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
  rw [le_div_iff₀ hθ, mul_comm, Function.comp_apply]
  linarith [Real.add_one_le_exp (θ * H (q (r n)) δ)]

open LatticeDag.Energy

theorem ae_choice {fam : CouplingFamily} {B : Boxes fam} (h : FamilyLeaves B) {S : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂volume.restrict fam.I, S n δ) :
    ∀ᵐ δ ∂volume.restrict fam.I, δ ∈ fam.I ∧ (∀ n, S n δ) ∧ ∃ (p : ℕ → ℕ) (hp : StrictMono p),
      Choice ((fam.tr δ).sub p B.c hp B.mono) ∧
      VacuumLower (tr := (fam.tr δ).sub p B.c hp B.mono) fun i N => B.w δ (p i) (B.c N) := by
  obtain ⟨θ, hθ, C, hC, rare⟩ := h.deficits.rare
  have all := ae_coupling (fun i => (h.limits.integrable i).1.aestronglyMeasurable)
    h.deficits.meas (mean_energy h) hθ hC rare
    (S := fun n δ => S n δ ∧
      Tendsto (fun N => Real.exp (-B.w δ n (B.c N)) * ‖vac (massless (fam.tr δ)) n (B.c N)‖) atTop
        (𝓝 (Real.exp (-((fam.tr δ).side n ^ 4 * B.H n δ)))) ∧
      Tendsto (fun N => Energy.ratio ((fam.tr δ).size n (B.c N)) ((fam.tr δ).β n (B.c N))) atTop
        (𝓝 (Real.exp (-((fam.tr δ).side n ^ 4 * B.u n δ)))) ∧
      Tendsto (fun N => Energy.energy (fam.tr δ) n (B.c N)) atTop (𝓝 (B.e n δ)))
    (fun n => (cond n).and ((h.limits.vacuum n).and ((h.limits.ratio n).and (h.limits.energy n)))) measurableSet_Icc
  filter_upwards [all] with δ hδ'
  obtain ⟨hδ, hS, p, hp, he, K, hK⟩ := hδ'
  refine ⟨hδ, fun n => (hS n).1, p, hp, ⟨Eventually.of_forall fun i => ⟨_, Real.exp_pos _, (hS (p i)).2.2.1⟩,
    fun i => B.e (p i) δ, Eventually.of_forall fun i => (hS (p i)).2.2.2, he⟩, K + 1, Eventually.of_forall fun i => ?_⟩
  have side : 0 < (fam.tr δ).side (p i) := by
    rw [← (fam.tr δ).lattice_side (p i) 0]
    have := ((fam.tr δ).lattice (p i) 0).lower
    have := (fam.tr δ).a_pos 0
    positivity
  have lt : Real.exp (-((fam.tr δ).side (p i) ^ 4 * (K + 1))) < Real.exp (-((fam.tr δ).side (p i) ^ 4 * B.H (p i) δ)) := by
    apply Real.exp_lt_exp.2
    have : (0 : ℝ) < (fam.tr δ).side (p i) ^ 4 := by positivity
    nlinarith [hK i]
  filter_upwards [(hS (p i)).2.1.eventually (lt_mem_nhds lt)] with N hN
  change Real.exp (B.w δ (p i) (B.c N) - (K + 1) * (fam.tr δ).side (p i) ^ 4) ≤ ‖vac (massless (fam.tr δ)) (p i) (B.c N)‖
  have e1 : Real.exp (B.w δ (p i) (B.c N) - (K + 1) * (fam.tr δ).side (p i) ^ 4) =
      Real.exp (B.w δ (p i) (B.c N)) * Real.exp (-((fam.tr δ).side (p i) ^ 4 * (K + 1))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e1]
  calc _ ≤ Real.exp (B.w δ (p i) (B.c N)) *
        (Real.exp (-B.w δ (p i) (B.c N)) * ‖vac (massless (fam.tr δ)) (p i) (B.c N)‖) :=
        mul_le_mul_of_nonneg_left hN.le (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

end SectorGap

#print axioms SectorGap.ae_coupling
#print axioms SectorGap.ae_choice
