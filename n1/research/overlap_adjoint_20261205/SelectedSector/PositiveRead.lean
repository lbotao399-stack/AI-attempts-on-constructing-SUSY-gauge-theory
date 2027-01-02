import SelectedSector.Read

/-! A weak lower bound on positive measurements needs no upper
integrable envelope in the selected variable. Only the lower limit
of the common nonnegative costs is used. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


variable {Λ : Type} [MeasurableSpace Λ] {μ : Measure Λ} {f : Λ → ℝ} {b : ℝ}

def PositiveRead (μ : Measure Λ) (f : Λ → ℝ) (b : ℝ) : Prop :=
  AEStronglyMeasurable f μ ∧ ∃ d : ℕ → Λ → ℝ≥0∞,
    (∀ n, AEMeasurable (d n) μ) ∧
    (∀ᵐ l ∂μ, ENNReal.ofReal (f l) ≤ liminf (fun n => d n l) atTop) ∧
    liminf (fun n => ∫⁻ l, d n l ∂μ) atTop ≤ ENNReal.ofReal b

theorem PositiveRead.bound (h : PositiveRead μ f b)
    (hf : 0 ≤ᵐ[μ] f) (hb : 0 ≤ b) :
    Integrable f μ ∧ (∫ l, f l ∂μ) ≤ b := by
  obtain ⟨hm,d,hd,hl,he⟩ := h
  have hx := (lintegral_mono_ae hl).trans ((lintegral_liminf_le' hd).trans he)
  have hi := (lintegral_ofReal_ne_top_iff_integrable hm hf).mp
    (ne_of_lt (hx.trans_lt ENNReal.ofReal_lt_top))
  rw [←ofReal_integral_eq_lintegral_ofReal hi hf] at hx
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff hb).mp hx⟩

theorem PositiveRead.scalar {d : ℕ → Λ → ℝ} (hi : ∀ n, Integrable (d n) μ)
    (hp : ∀ n, 0 ≤ᵐ[μ] d n)
    (hl : ∀ᵐ l ∂μ, Tendsto (fun n => d n l) atTop (𝓝 (f l)))
    (he : Tendsto (fun n => ∫ l, d n l ∂μ) atTop (𝓝 b)) :
    PositiveRead μ f b := by
  refine ⟨aestronglyMeasurable_of_tendsto_ae _ (fun n => (hi n).1) hl,
    fun n l => ENNReal.ofReal (d n l),fun n => (hi n).1.aemeasurable.ennreal_ofReal,?_,?_⟩
  · filter_upwards [hl] with l h
    exact (ENNReal.tendsto_ofReal h).liminf_eq.ge
  · simp_rw [←fun n => ofReal_integral_eq_lintegral_ofReal (hi n) (hp n)]
    exact (ENNReal.tendsto_ofReal he).liminf_eq.le

#print axioms XuGap.SelectedSector.PositiveRead
#print axioms XuGap.SelectedSector.PositiveRead.bound
#print axioms XuGap.SelectedSector.PositiveRead.scalar
end XuGap.SelectedSector
