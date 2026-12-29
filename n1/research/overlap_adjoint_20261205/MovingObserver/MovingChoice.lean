import MovingSource

/-! One choice per history for all degrees and requests.
The exceptional set depends on the geometric tests and on the tilted
sum. It is independent of the word, its partition and its masks. -/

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

def rate (s : ActualU1ResidualStage) (h : ℝ) (E : Set Ω) (ω : Ω) : ℝ := by
  classical
  exact if ω ∈ E then 1/s.mass else 2/h

theorem select_reading
    (hl : Measurable links)
    (hμ : Measure.map links ν = linkMeasure s.reference.geometry.n)
    (hρ : 0 < s.rho) (hm' : s.mass < 1)
    (Z : Ω → Site s.reference.geometry.n → ℝ) (hn : ∀ ω t, 0 ≤ Z ω t)
    {h ε M r P : ℝ} (hh : 0 < h) (hb : 0 < b) (he : 0 < ε) (he' : ε ≤ 1/2)
    (hmh : s.mass^2 ≤ h^2) (hsmall : h^2 ≤ 1/2) (hM : 0 < M) (hr : 0 ≤ r)
    (hi : ∀ i, Integrable (fun ω => marked (links ω) s.mass (Z ω) i)
      (sea s.reference ν links s.mass))
    (hp : ∀ i, (∫ ω, marked (links ω) s.mass (Z ω) i ∂sea s.reference ν links s.mass) ≤ P)
    (hmeas : Measurable (totalMark links Z s.mass (h^2) r))
    (B : Set Ω) (hB : MeasurableSet B)
    (hd : ∀ ω ∉ B, gaugeDensity s.reference.beta (links ω) ≠ 0 →
      Nonempty (Data (p ω) (T ω) (links ω) b (h^2) ε M r (Z ω))) :
    let law := sea s.reference ν links s.mass
    let E := B ∪ {ω | M < totalMark links Z s.mass (h^2) r ω}
    MeasurableSet E ∧ law.real E ≤ law.real B +
      48 * (s.reference.geometry.n:ℝ)^4 * h^2 * r * P / M ∧
    ∃ F : Ω → Fine s.reference.geometry.n →ₗ[ℂ] Fine s.reference.geometry.n,
      ∀ᵐ ω ∂law, Readable (links ω) (measured (p ω) (T ω) b (W ω))
        s.mass (rate s h E ω) (F ω) ∧
      (ω ∉ E → ∀ q τ, τ ≤ (1-ε)*h^2 →
        HiddenGap (links ω) (measured (p ω) (T ω) b (W ω)) q τ) := by
  classical
  haveI := stage_probability s ν links hl hμ hρ
  have hm := residual_mass_pos s hρ
  let law := sea s.reference ν links s.mass
  let E := B ∪ {ω | M < totalMark links Z s.mass (h^2) r ω}
  refine ⟨hB.union (measurableSet_lt measurable_const hmeas),
    failure_budget law links Z s.mass (h^2) r M B (sq_nonneg _) hr hM hn hi hp E ?_,?_⟩
  · exact Filter.Eventually.of_forall fun ω hw hZ ht =>
      ht.elim hw (fun hgt => (not_lt_of_ge hZ) hgt)
  · have hs (ω) : ∃ F, gaugeDensity s.reference.beta (links ω) ≠ 0 →
        Readable (links ω) (measured (p ω) (T ω) b (W ω)) s.mass (rate s h E ω) F ∧
        (ω ∉ E → ∀ q τ, τ ≤ (1-ε)*h^2 →
          HiddenGap (links ω) (measured (p ω) (T ω) b (W ω)) q τ) := by
      by_cases ha : gaugeDensity s.reference.beta (links ω) ≠ 0
      · by_cases hw : ω ∈ E
        · obtain ⟨F,hf⟩ := fallback (links ω) (measured (p ω) (T ω) b (W ω))
            s.reference.beta s.mass ha hm hm'
          exact ⟨F,fun _ => ⟨by simpa only [rate,if_pos hw] using hf,
            fun h0 => False.elim (h0 hw)⟩⟩
        · have h0 : ω ∉ B := fun h0 => hw (Or.inl h0)
          have hZ : totalMark links Z s.mass (h^2) r ω ≤ M :=
            le_of_not_gt fun h0 => hw (Or.inr h0)
          obtain ⟨d⟩ := hd ω h0 ha
          obtain ⟨F,hf⟩ := moving_readable (links ω) s.reference.beta s.mass ha hm hm'
            (p ω) (T ω) (W := W ω) hh hb he he' hmh hsmall hr (hn ω) d hZ
          have hg := physical_estimate (p ω) (T ω) (links ω) b (h^2) ε M r (Z ω) d
            (W ω) s.reference.beta s.mass ha hm hmh hsmall hr (hn ω) hb he hZ
          exact ⟨F,fun _ => ⟨by simpa only [rate,if_neg hw] using hf,fun _ => hg.2.2⟩⟩
      · exact ⟨0,fun h0 => False.elim (ha h0)⟩
    choose F hF using hs
    refine ⟨F,?_⟩
    filter_upwards [stage_admitted s ν links hl] with ω ha
    exact hF ω ha

#print axioms XuGap.MovingObserver.select_reading

end XuGap.MovingObserver
