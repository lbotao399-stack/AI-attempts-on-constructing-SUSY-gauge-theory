import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Only the countable comparisons have to be measurable. No measurable
choice of an orthonormal basis in the field fibers is used. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {Λ : Type} [MeasurableSpace Λ] {μ : Measure Λ}

/-- Vanishing in mean of any sequence of upper bounds suffices. -/
theorem dominated_zero (f : Λ → ℝ) (g : ℕ → Λ → ℝ)
    (hf : ∀ l, 0 ≤ f l) (hg : ∀ n, Integrable (g n) μ)
    (hle : ∀ n, ∀ᵐ l ∂μ, f l ≤ g n l)
    (hlim : Tendsto (fun n => ∫ l, g n l ∂μ) atTop (𝓝 0)) :
    ∀ᵐ l ∂μ, f l = 0 := by
  let u := fun l => ⨅ n, ENNReal.ofReal (g n l)
  have hu : AEMeasurable u μ :=
    AEMeasurable.iInf (fun n => (hg n).aemeasurable.ennreal_ofReal)
  have h0 : (∫⁻ l, u l ∂μ) = 0 := by
    apply nonpos_iff_eq_zero.mp
    have ht := ENNReal.tendsto_ofReal hlim
    rw [ENNReal.ofReal_zero] at ht
    apply ge_of_tendsto ht
    filter_upwards with n
    rw [ofReal_integral_eq_lintegral_ofReal (hg n)
      ((hle n).mono fun l h => (hf l).trans h)]
    exact lintegral_mono fun l => iInf_le _ n
  filter_upwards [ae_all_iff.2 hle, (lintegral_eq_zero_iff' hu).mp h0] with l hl hz
  have hi : ENNReal.ofReal (f l) ≤ u l :=
    le_iInf fun n => ENNReal.ofReal_le_ofReal (hl n)
  rw [show u l = 0 from hz, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hi
  exact le_antisymm hi (hf l)

variable {H : Λ → Type} [∀ l, NormedAddCommGroup (H l)]

/-- A sequence of approximants for each of the countably many
fundamental sections forces membership in the fiberwise closure. -/
theorem mem_closure_ae (w : ∀ l, H l) (M : ∀ l, Set (H l))
    (u : ℕ → ∀ l, H l) (hu : ∀ n l, u n l ∈ M l)
    (hi : ∀ n, Integrable (fun l => ‖w l - u n l‖^2) μ)
    (ht : Tendsto (fun n => ∫ l, ‖w l - u n l‖^2 ∂μ) atTop (𝓝 0)) :
    ∀ᵐ l ∂μ, w l ∈ closure (M l) := by
  have hz := dominated_zero (fun l => Metric.infDist (w l) (M l) ^ 2)
    _ (fun l => sq_nonneg _) hi (fun n => Eventually.of_forall fun l =>
      pow_le_pow_left₀ Metric.infDist_nonneg
        ((Metric.infDist_le_dist_of_mem (hu n l)).trans_eq (dist_eq_norm _ _)) 2) ht
  filter_upwards [hz] with l h
  exact (Metric.mem_closure_iff_infDist_zero ⟨_,hu 0 l⟩).mpr (sq_eq_zero_iff.mp h)

#print axioms XuGap.SelectedSector.dominated_zero
#print axioms XuGap.SelectedSector.mem_closure_ae
end XuGap.SelectedSector
