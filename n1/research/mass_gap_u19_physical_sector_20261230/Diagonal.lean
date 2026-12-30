import PhysicalSector.Concentration
/-! First send the short-distance index to infinity at fixed separation,
then the separation to infinity. Only after these estimates choose a diagonal. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology ComplexConjugate
namespace PhysicalSector
variable {Λ ι : Type} [MeasurableSpace Λ] {μ : Measure Λ} [Fintype ι]

theorem clustered {A : ℕ → ℕ → ℂ} {B : ℕ → ℕ → ℝ} {b : ℕ → ℝ} {z : ℂ}
    (ha : ∀ t, Tendsto (A t) atTop (𝓝 z))
    (hb : ∀ t, Tendsto (B t) atTop (𝓝 (b t)))
    (hz : Tendsto b atTop (𝓝 (‖z‖^2))) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in atTop, ∀ᶠ q in atTop,
      B t q + ‖z‖^2 - 2 * (A t q * conj z).re < ε := by
  have val : (z * conj z).re = ‖z‖^2 := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  filter_upwards [hz.eventually (gt_mem_nhds (lt_add_of_pos_right _ he))] with t ht
  have lim := ((hb t).add_const (‖z‖^2)).sub
    (((Complex.continuous_re.tendsto _).comp ((ha t).mul_const (conj z))).const_mul 2)
  have h : b t + ‖z‖^2 - 2 * (z * conj z).re < ε := by
    rw [val]
    linarith
  exact lim.eventually (gt_mem_nhds h)

theorem diagonal (F : ℕ → ℕ → ι → Λ → ℂ) (z : ι → ℂ)
    (hi : ∀ t q i, Integrable (fun x => ‖F t q i x - z i‖^2) μ)
    (hu : ∀ i, ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ᶠ q in atTop,
      (∫ x, ‖F t q i x - z i‖^2 ∂μ) < ε) :
    ∃ t q : ℕ → ℕ, Tendsto t atTop atTop ∧ Tendsto q atTop atTop ∧
      ∀ᵐ x ∂μ, ∀ i, Tendsto (fun j => F (t j) (q j) i x) atTop (𝓝 (z i)) := by
  have small (n : ℕ) : ∃ t q : ℕ, n ≤ t ∧ n ≤ q ∧ ∀ i,
      (∫ x, ‖F t q i x - z i‖^2 ∂μ) < 1 / ((n : ℝ) + 1) := by
    obtain ⟨t, ht, h⟩ := ((eventually_ge_atTop n).and
      (eventually_all.mpr fun i => hu i (1 / ((n : ℝ) + 1)) (by positivity))).exists
    obtain ⟨q, hq, u⟩ := ((eventually_ge_atTop n).and (eventually_all.mpr h)).exists
    exact ⟨t, q, ht, hq, u⟩
  choose t q ht hq h using small
  have lim (i) : Tendsto (fun n => ∫ x, ‖F (t n) (q n) i x - z i‖^2 ∂μ) atTop (𝓝 0) :=
    squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => (h n i).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨r, mr, good⟩ := simultaneous (fun n => F (t n) (q n)) z (fun n => hi _ _) lim
  exact ⟨t ∘ r, q ∘ r, (tendsto_atTop_mono ht tendsto_id).comp mr.tendsto_atTop,
    (tendsto_atTop_mono hq tendsto_id).comp mr.tendsto_atTop, good⟩

#print axioms PhysicalSector.clustered
#print axioms PhysicalSector.diagonal
end PhysicalSector
