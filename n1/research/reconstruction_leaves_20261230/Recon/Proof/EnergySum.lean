import Recon.Compose.Family

/-! # The node `EnergySum`: the energy is integrable, and its negative part is small in large volumes

`dominated` is also used by `Vanish`: the negative part is bounded uniformly in all volumes. -/

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal
open LatticeDag.Energy

namespace Recon.Family.Sum

variable {X : Model} {c : ℕ → ℕ} {D r d : ℕ → ℕ → ℝ → ℝ}

/-- The limits at one coupling, along the shifted sequence. -/
theorem at_lim (g : X.Good) (L : Lim X c D r d) (i l : ℕ) {x : ℝ} (hx : x ∈ Ioo X.lo X.hi) (h0 : D i l x ≠ 0) (h1 : r i l x ≠ 0) :
    X.At x i (fun j => c j + l * X.K) (ham X D i l x) (r i l x) (en X r d i l x) := by
  have h := Ioo_subset_Icc_self hx
  refine ⟨lt_of_le_of_ne ((L.hr i l).2 x h).1 (Ne.symm h1), ?_, L.ratio i l x h h0, L.energy i l x hx h0 h1⟩
  have p : 0 < D i l x := lt_of_le_of_ne ((L.hD i l).2.1 x h) (Ne.symm h0)
  rw [ham, mul_neg, neg_neg, mul_div_cancel₀ _ (g.V i).ne', Real.exp_log p]
  exact L.vacuum i l x h

/-- One value that is not zero leaves finitely many zeros. -/
theorem zeros {a b : ℝ} {f : ℝ → ℝ} (h : AnalyticOnNhd ℝ f (Icc a b)) (e : ∃ x ∈ Icc a b, f x ≠ 0) : {x ∈ Icc a b | f x = 0}.Finite := by
  by_contra n
  obtain ⟨z, hz, ac⟩ := Set.Infinite.exists_accPt_of_subset_isCompact n isCompact_Icc (sep_subset _ _)
  obtain ⟨x, hx, hn⟩ := e
  refine hn (h.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_Icc hz ?_ hx)
  exact (frequently_mem_iff_neBot.2 ac).mono fun _ h => h.2

theorem ae_at (g : X.Good) (L : Lim X c D r d) (i l : ℕ) (e : ∃ x ∈ Icc X.lo X.hi, r i l x ≠ 0) :
    ∀ᵐ x ∂volume.restrict (Icc X.lo X.hi), x ∈ Ioo X.lo X.hi ∧
      X.At x i (fun j => c j + l * X.K) (ham X D i l x) (r i l x) (en X r d i l x) := by
  have f := ((((L.hD i l).2.2.union (zeros (L.hr i l).1 e)).union (finite_singleton X.lo)).union (finite_singleton X.hi)).measure_zero
    (volume : Measure ℝ)
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (compl_mem_ae_iff.2 f)] with x hx hn
  simp only [mem_compl_iff, mem_union, mem_singleton_iff, not_or] at hn
  have h : x ∈ Ioo X.lo X.hi := ⟨lt_of_le_of_ne hx.1 (Ne.symm hn.1.2), lt_of_le_of_ne hx.2 hn.2⟩
  exact ⟨h, at_lim g L i l h (fun k => hn.1.1.1 ⟨hx, k⟩) fun k => hn.1.1.2 ⟨hx, k⟩⟩

theorem meas_en (L : Lim X c D r d) (i l : ℕ) : AEStronglyMeasurable (en X r d i l) (volume.restrict (Icc X.lo X.hi)) := by
  have a := ((L.hr i l).1.deriv.continuousOn.aemeasurable (μ := volume) measurableSet_Icc)
  have b := ((L.hr i l).1.continuousOn.aemeasurable (μ := volume) measurableSet_Icc)
  have e := ((L.hd i l).aemeasurable (μ := volume) measurableSet_Icc)
  exact ((((a.div b).div e).const_mul _).div_const _).aestronglyMeasurable

theorem meas_ham (L : Lim X c D r d) (i l : ℕ) : AEMeasurable (ham X D i l) (volume.restrict (Icc X.lo X.hi)) :=
  ((Real.measurable_log.comp_aemeasurable ((L.hD i l).1.continuousOn.aemeasurable measurableSet_Icc)).div_const _).neg

/-- The moment as a real integral. -/
theorem moment (L : Lim X c D r d) : ∃ θ > 0, ∃ W : ℝ, 0 ≤ W ∧ ∀ i l, IntegrableOn (fun x => Real.exp (θ * ham X D i l x)) (Icc X.lo X.hi) ∧
    ∫ x in Icc X.lo X.hi, Real.exp (θ * ham X D i l x) ≤ W := by
  obtain ⟨θ, h0, C, hC, k⟩ := L.moment
  refine ⟨θ, h0, C.toReal, ENNReal.toReal_nonneg, fun i l => ?_⟩
  have p : 0 ≤ᵐ[volume.restrict (Icc X.lo X.hi)] fun x => Real.exp (θ * ham X D i l x) := .of_forall fun x => (Real.exp_pos _).le
  have m : AEStronglyMeasurable (fun x => Real.exp (θ * ham X D i l x)) (volume.restrict (Icc X.lo X.hi)) :=
    (Real.measurable_exp.comp_aemeasurable ((meas_ham L i l).const_mul θ)).aestronglyMeasurable
  refine ⟨⟨m, (hasFiniteIntegral_iff_ofReal p).2 ((k i l).trans_lt hC.lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae p m]
  exact ENNReal.toReal_mono hC (k i l)

/-- The energy is integrable, and its negative part is bounded uniformly in all volumes and in `l`. -/
theorem dominated (g : X.Good) (hc : StrictMono c) (L : Lim X c D r d) : ∃ G : ℝ, 0 ≤ G ∧ ∀ i l, (∃ x ∈ Icc X.lo X.hi, r i l x ≠ 0) →
    IntegrableOn (en X r d i l) (Icc X.lo X.hi) ∧ ∫ x in Icc X.lo X.hi, max (-(en X r d i l x)) 0 ≤ G := by
  obtain ⟨θ, h0, W, hW, k⟩ := moment L
  obtain ⟨C, hC⟩ := g.growth θ h0
  refine ⟨|C| * W, by positivity, fun i l e => ?_⟩
  have b : ∀ᵐ x ∂volume.restrict (Icc X.lo X.hi), |en X r d i l x| ≤ |C| * Real.exp (θ * ham X D i l x) := by
    filter_upwards [ae_at g L i l e] with x hx
    exact (hC i x hx.1 _ (hc.add_const _) _ _ _ hx.2).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
  have I : IntegrableOn (en X r d i l) (Icc X.lo X.hi) := ((k i l).1.const_mul |C|).mono' (meas_en L i l) b
  refine ⟨I, ?_⟩
  calc ∫ x in Icc X.lo X.hi, max (-(en X r d i l x)) 0 ≤ ∫ x in Icc X.lo X.hi, |C| * Real.exp (θ * ham X D i l x) :=
        integral_mono_ae I.neg_part ((k i l).1.const_mul _) (b.mono fun x hx => (max_le (neg_le_abs _) (abs_nonneg _)).trans hx)
    _ ≤ |C| * W := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (k i l).2 (abs_nonneg C)

/-- A large deficit has a small weight. -/
theorem cut {θ : ℝ} (h0 : 0 < θ) (A : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℝ, A * Real.exp (-(θ / 2 * K)) ≤ δ := by
  have t : Tendsto (fun K : ℝ => A * Real.exp (-(θ / 2 * K))) atTop (𝓝 (A * 0)) :=
    ((Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (half_pos h0)))).const_mul A
  rw [mul_zero] at t
  exact (t.eventually (ge_mem_nhds hδ)).exists

end Sum

open Sum

theorem energySum : EnergySum := by
  intro X g c D r d hc L
  obtain ⟨G, -, hG⟩ := dominated g hc L
  refine ⟨fun i l e => (hG i l e).1, fun ε he => ?_⟩
  obtain ⟨θ, h0, W, hW, k⟩ := moment L
  obtain ⟨C, hC⟩ := g.growth (θ / 2) (half_pos h0)
  obtain ⟨K, hK⟩ := cut h0 (|C| * W) (half_pos he)
  have len : 0 < X.hi - X.lo := sub_pos.2 (lt' g)
  filter_upwards [g.sign K (ε / 2 / (X.hi - X.lo)) (by positivity)] with i hi l e
  set A := |C| * Real.exp (-(θ / 2 * K)) with hA
  have A0 : 0 ≤ A := by positivity
  have b : ∀ᵐ x ∂volume.restrict (Icc X.lo X.hi),
      max (-(en X r d i l x)) 0 ≤ ε / 2 / (X.hi - X.lo) + A * Real.exp (θ * ham X D i l x) := by
    filter_upwards [ae_at g L i l e] with x hx
    have p : 0 ≤ A * Real.exp (θ * ham X D i l x) := by positivity
    have q : 0 < ε / 2 / (X.hi - X.lo) := by positivity
    rcases le_or_lt (ham X D i l x) K with h | h
    · exact max_le ((hi x hx.1 _ (hc.add_const _) _ _ _ hx.2 h).trans (by linarith)) (by linarith)
    · have h1 := hC i x hx.1 _ (hc.add_const _) _ _ _ hx.2
      have h2 : C * Real.exp (θ / 2 * ham X D i l x) ≤ A * Real.exp (θ * ham X D i l x) := by
        rw [hA, mul_assoc, ← Real.exp_add]
        refine mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg C)
        nlinarith
      exact max_le ((neg_le_abs _).trans (by linarith)) (by linarith)
  have cI : IntegrableOn (fun _ : ℝ => ε / 2 / (X.hi - X.lo)) (Icc X.lo X.hi) := integrableOn_const.2 (Or.inr measure_Icc_lt_top)
  refine (integral_mono_ae (hG i l e).1.neg_part (cI.add ((k i l).1.const_mul A)) b).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add cI ((k i l).1.const_mul A), integral_const_mul, setIntegral_const, Real.volume_real_Icc_of_le (lt' g).le, smul_eq_mul,
    mul_div_cancel₀ _ len.ne']
  have := mul_le_mul_of_nonneg_left (k i l).2 A0
  have e2 : A * W = |C| * W * Real.exp (-(θ / 2 * K)) := by rw [hA]; ring
  linarith

example : EnergySum := energySum

end Recon.Family
#print axioms Recon.Family.energySum
