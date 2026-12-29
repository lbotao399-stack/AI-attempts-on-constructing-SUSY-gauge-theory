import MovingPaths

/-! A Borel row reading on the actual unaugmented process.
Both estimates use exactly the same measurable hull of the raw test.
The hull has the same outer measure as the test. -/

noncomputable section
open Finset XuGap.Sprint07 XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01
open scoped InnerProductSpace Matrix
namespace XuGap.MovingObserver
set_option maxHeartbeats 1600000

open MeasureTheory XuGap.PositiveHistory XuGap.OriginalMeasure

variable (s : ActualU1ResidualStage) {Ω : Type*} [MeasurableSpace Ω]
  (ν : Measure Ω) (links : Ω → s.reference.gaugeConfig)
  {k : ℕ} {Λ : Type*} [Fintype Λ]
  (p : Ω → Site k → Site s.reference.geometry.n × Λ → ℝ)
  (T : Ω → Site k → Site s.reference.geometry.n × Λ → Fibre →ₗᵢ[ℂ] Fibre)
  (b : ℝ) (W : Ω → ℝ)

theorem actual_selection
    (hpath : ∀ i a, Measurable fun ω => p ω i a)
    (hT : ∀ i a v, Measurable fun ω => T ω i a v)
    (hW : Measurable W)
    (hl : Measurable links)
    (hμ : Measure.map links ν = linkMeasure s.reference.geometry.n)
    (hρ : 0 < s.rho) (hm' : s.mass < 1)
    (Z : Ω → Site s.reference.geometry.n → ℝ) (hn : ∀ ω t, 0 ≤ Z ω t)
    {h ε M r P : ℝ} (hh : 0 < h) (hb : 0 < b) (he : 0 < ε) (he' : ε ≤ 1/2)
    (hmh : s.mass^2 ≤ h^2) (hsmall : h^2 ≤ 1/2) (hM : 0 < M) (hr : 0 ≤ r)
    (hi : ∀ i, Integrable (fun ω => marked (links ω) s.mass (Z ω) i)
      (sea s.reference ν links s.mass))
    (hp : ∀ i, (∫ ω, marked (links ω) s.mass (Z ω) i ∂sea s.reference ν links s.mass) ≤ P)
    (B : Set Ω)
    (hd : ∀ ω ∉ B, gaugeDensity s.reference.beta (links ω) ≠ 0 →
      Nonempty (Data (p ω) (T ω) (links ω) b (h^2) ε M r (Z ω))) :
    let law := sea s.reference ν links s.mass
    let C := fun ω => measured (p ω) (T ω) b (W ω)
    let E := toMeasurable law (B ∪ {ω | M < totalMark links Z s.mass (h^2) r ω})
    MeasurableSet E ∧ law.real E ≤ law.real B +
      48 * (s.reference.geometry.n:ℝ)^4 * h^2 * r * P / M ∧
    ∃ F : Ω → Fine s.reference.geometry.n →ₗ[ℂ] Fine s.reference.geometry.n,
      Measurable (fun ω => (F ω).toContinuousLinearMap) ∧
      (∀ f : Ω → s.reference.slots → ℂ, Measurable f →
        Measurable (fun ω => row (F ω (column (f ω))))) ∧
      ∀ ω, gaugeDensity s.reference.beta (links ω) ≠ 0 →
      Readable (links ω) (C ω) s.mass (rate s h E ω) (F ω) ∧
      (ω ∉ E →
        (∀ x, low (links ω) (h^2) x = x →
          Real.exp (W ω) / b * ((1-ε) * ‖x‖^2) ≤ ‖C ω x‖^2 ∧
          (1-ε) * ‖x‖^2 ≤ ‖normalized (C ω) x‖^2) ∧
        (∀ v, normalized (C ω) v = 0 →
          (1-ε)*h^2 * ‖v‖^2 ≤ ‖dirac (links ω) v‖^2) ∧
        (∀ q τ, τ ≤ (1-ε)*h^2 → HiddenGap (links ω) (C ω) q τ)) := by
  classical
  haveI := stage_probability s ν links hl hμ hρ
  have hm := residual_mass_pos s hρ
  let law := sea s.reference ν links s.mass
  let A := B ∪ {ω | M < totalMark links Z s.mass (h^2) r ω}
  let E := toMeasurable law A
  have hc := measurable_paths p T b W hpath hT hW
  have hu : law.real E = law.real A := by
    rw [measureReal_def,measureReal_def,measure_toMeasurable]
  refine ⟨measurableSet_toMeasurable _ _,hu.trans_le
    (failure_budget law links Z s.mass (h^2) r M B (sq_nonneg _) hr hM hn hi hp A ?_),?_⟩
  · exact Filter.Eventually.of_forall fun ω hw hZ ht =>
      ht.elim hw (fun hgt => (not_lt_of_ge hZ) hgt)
  · let C := fun ω => measured (p ω) (T ω) b (W ω)
    have hs (ω) (hw : ω ∉ E) (ha : gaugeDensity s.reference.beta (links ω) ≠ 0) :
        (∀ x, C ω x = 0 → ‖low (links ω) (h^2) x‖^2 ≤ 1/2 * ‖x‖^2) ∧
        (∀ x, low (links ω) (h^2) x = x →
          Real.exp (W ω) / b * ((1-ε) * ‖x‖^2) ≤ ‖C ω x‖^2 ∧
          (1-ε) * ‖x‖^2 ≤ ‖normalized (C ω) x‖^2) ∧
        (∀ v, normalized (C ω) v = 0 →
          (1-ε)*h^2 * ‖v‖^2 ≤ ‖dirac (links ω) v‖^2) ∧
        (∀ q τ, τ ≤ (1-ε)*h^2 → HiddenGap (links ω) (C ω) q τ) := by
      have hA : ω ∉ A := fun hx => hw (subset_toMeasurable law A hx)
      have h0 : ω ∉ B := fun h0 => hA (Or.inl h0)
      have hZ : totalMark links Z s.mass (h^2) r ω ≤ M :=
        le_of_not_gt fun h0 => hA (Or.inr h0)
      obtain ⟨d⟩ := hd ω h0 ha
      have hg := physical_estimate (p ω) (T ω) (links ω) b (h^2) ε M r (Z ω) d
        (W ω) s.reference.beta s.mass ha hm hmh hsmall hr (hn ω) hb he hZ
      refine ⟨?_,hg⟩
      have hz := (tilt_trace (links ω) s.reference.beta s.mass (h^2) r ha hm hmh hsmall hr
        d.H (Z ω) (hn ω) d.strong).trans hZ
      have hv := actual_deficit (p ω) (T ω) (links ω) b (h^2) ε M r (Z ω) d hz
      have hs : 0 < wave b (W ω) := div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr hb)
      intro x hx
      exact (invisible_projection (links ω) (C ω) hs he
        (column_bound (p ω) (T ω) b _ d.path_nonneg d.rows d.columns)
        (fun v hy => low_retained (p ω) (T ω) b _ d.columns v (hv v hy)) x hx).trans
        (mul_le_mul_of_nonneg_right he' (sq_nonneg _))
    obtain ⟨F,hF,hf⟩ := measurable_selection links hl C hc s.reference.beta s.mass hm hm' hh E
      (measurableSet_toMeasurable _ _) (fun ω hw ha => (hs ω hw ha).1)
    refine ⟨F,measurable_reading F hF,hF,?_⟩
    intro ω ha
    exact ⟨hf ω ha,fun hw => (hs ω hw ha).2⟩

#print axioms XuGap.MovingObserver.actual_selection

end XuGap.MovingObserver
