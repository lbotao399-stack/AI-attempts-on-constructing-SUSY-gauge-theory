import SelectedSector.PositiveIntegral

/-! It suffices that a positive piece survives on a further
subsequence. Both the piece and its error may depend on the
subsequence. Only the error there has to tend to zero in measure. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {f : ℕ → Y → ℝ}

theorem integral_survives (int : ∀ n, Integrable (f n) μ) (pos : ∀ n y, 0 ≤ f n y)
    (keep : ∀ c : ℕ → ℕ, StrictMono c →
      ∃ d : ℕ → ℕ, StrictMono d ∧ ∃ s : Set Y, μ s ≠ 0 ∧ ∃ e : ℕ → Y → ℝ,
        TendstoInMeasure (μ.restrict s) e atTop 0 ∧
        ∀ᵐ y ∂μ.restrict s, ∃ b > 0, ∀ᶠ j in atTop, b ≤ f (c (d j)) y + e j y) :
    ∃ b > 0, ∀ᶠ n in atTop, b ≤ ∫ y, f n y ∂μ := by
  by_contra hf
  obtain ⟨c,hc,vanish⟩ := zero_ae_subsequence int pos hf
  obtain ⟨d,hd,s,hs,e,he,hp⟩ := keep c hc
  obtain ⟨r,hr,hzero⟩ := he.exists_seq_tendsto_ae
  obtain ⟨y,_,hy,hf',b,hb,hl⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hs (hzero.and ((ae_restrict_of_ae vanish).and hp))
  have h : Tendsto (fun j => f (c (d (r j))) y + e (r j) y) atTop (𝓝 (0:ℝ)) := by
    simpa only [Function.comp_def,Pi.zero_apply,add_zero] using
      (hf'.comp (hd.comp hr).tendsto_atTop).add hy
  exact not_le.mpr hb (ge_of_tendsto h (hr.tendsto_atTop.eventually hl))

theorem measured_survival (int : ∀ n, Integrable (f n) μ) (pos : ∀ n y, 0 ≤ f n y)
    {s : Set Y} (hs : μ s ≠ 0) {e : ℕ → Y → ℝ} (he : TendstoInMeasure (μ.restrict s) e atTop 0)
    (keep : ∀ᵐ y ∂μ.restrict s, ∃ b > 0, ∀ᶠ j in atTop, b ≤ f j y + e j y) :
    ∃ b > 0, ∀ᶠ n in atTop, b ≤ ∫ y, f n y ∂μ := by
  refine integral_survives int pos fun c hc =>
    ⟨id,strictMono_id,s,hs,fun j => e (c j),fun ε hε => (he ε hε).comp hc.tendsto_atTop,?_⟩
  filter_upwards [keep] with y hy
  obtain ⟨b,hb,h⟩ := hy
  exact ⟨b,hb,hc.tendsto_atTop.eventually h⟩

#print axioms XuGap.SelectedSector.integral_survives
#print axioms XuGap.SelectedSector.measured_survival
end XuGap.SelectedSector
