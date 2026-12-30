import PhysicalSector.Diagonal

/-! A single sequence of narrowing profiles, increasing offsets and
shorter distances. The mixed and sector limits are taken together. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace PhysicalSector

variable {Λ ι : Type} [MeasurableSpace Λ] {μ : Measure Λ} [Fintype ι]

theorem profiles (F : ℕ → ℕ → ℕ → ι → Λ → ℂ) (A : ℕ → ℕ → ℕ → ι → ℂ)
    (G : ℕ → ι → ℂ) (z : ι → ℂ)
    (hz : ∀ i, Tendsto (fun n => G n i) atTop (𝓝 (z i)))
    (ha : ∀ n i t, Tendsto (fun q => A n t q i) atTop (𝓝 (G n i)))
    (hi : ∀ n t q i, Integrable (fun x => ‖F n t q i x - G n i‖^2) μ)
    (hu : ∀ n i, ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ᶠ q in atTop,
      (∫ x, ‖F n t q i x - G n i‖^2 ∂μ) < ε) :
    ∃ r t q : ℕ → ℕ, StrictMono r ∧ Tendsto t atTop atTop ∧ Tendsto q atTop atTop ∧
      (∀ i, Tendsto (fun j => A (r j) (t j) (q j) i) atTop (𝓝 (z i))) ∧
      ∀ᵐ x ∂μ, ∀ i, Tendsto (fun j => F (r j) (t j) (q j) i x) atTop (𝓝 (z i)) := by
  let ε (n : ℕ) := 1 / ((n : ℝ)+1)
  have he (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have small (n : ℕ) : ∃ t q : ℕ, n ≤ t ∧ n ≤ q ∧ ∀ i,
      (∫ x, ‖F n t q i x - G n i‖^2 ∂μ) < ε n ∧ ‖A n t q i - G n i‖ < ε n := by
    obtain ⟨t, ht, b⟩ := ((eventually_ge_atTop n).and
      (eventually_all.mpr fun i => hu n i _ (he n))).exists
    have close (i) : ∀ᶠ q in atTop, ‖A n t q i - G n i‖ < ε n := by
      simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp (ha n i t) _ (he n))
    obtain ⟨q, hq, h⟩ := ((eventually_ge_atTop n).and
      (eventually_all.mpr fun i => (b i).and (close i))).exists
    exact ⟨t, q, ht, hq, h⟩
  choose t q ht hq h using small
  have l (i) : Tendsto (fun n => ∫ x, ‖(F n (t n) (q n) i x - G n i) - 0‖^2 ∂μ)
      atTop (𝓝 0) := by
    simp only [sub_zero]
    exact squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
      (fun n => (h n i).1.le) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨r, mr, good⟩ := simultaneous (fun n i x => F n (t n) (q n) i x - G n i)
    (fun _ => 0) (fun n i => by simpa only [sub_zero] using hi n (t n) (q n) i) l
  refine ⟨r, t ∘ r, q ∘ r, mr, (tendsto_atTop_mono ht tendsto_id).comp mr.tendsto_atTop,
    (tendsto_atTop_mono hq tendsto_id).comp mr.tendsto_atTop, fun i => ?_, ?_⟩
  · have c : Tendsto (fun n => A n (t n) (q n) i - G n i) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
        (fun n => (h n i).2.le) tendsto_one_div_add_atTop_nhds_zero_nat)
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using
      (c.add (hz i)).comp mr.tendsto_atTop
  · filter_upwards [good] with x hx
    intro i
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using
      (hx i).add ((hz i).comp mr.tendsto_atTop)

#print axioms PhysicalSector.profiles
end PhysicalSector
