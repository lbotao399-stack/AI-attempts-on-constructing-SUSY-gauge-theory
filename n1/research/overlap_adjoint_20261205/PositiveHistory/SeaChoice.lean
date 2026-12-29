import SeaEnvelope

/-! The exceptional set is selected before the output cells and masks.
Only the final observation needs measurability for the integral bound. -/

noncomputable section
open Finset MeasureTheory XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.PositiveHistory
set_option maxHeartbeats 1400000

variable {Ω τ : Type*} [MeasurableSpace Ω] [DecidableEq τ]
  (s : ActualU1ResidualStage) (μ : Measure Ω)
  (links : Ω → s.reference.gaugeConfig) (d : ℕ)
  (z z' : Ω → Fin (2*d) → s.reference.slots → ℂ)
  (hl : Measurable links)
  (hp : Measure.map links μ = linkMeasure s.reference.geometry.n) (hr : 0 < s.rho)
  {W R : ℝ} (hW : 0 ≤ W) (hR : 0 ≤ R)
  (hz : ∀ ω, gaugeDensity s.reference.beta (links ω) ≠ 0 → ∀ j,
    rowSize (z ω j) ≤ R ∧ rowSize (z' ω j) ≤ R)
  (M : Fin (2*d) → ℝ) (hM : ∀ j, 0 ≤ M j)
  (hi : ∀ j, Integrable (fun ω => rowDifference s links d z z' j ω ^ 2)
    (sea s.reference μ links s.mass))
  (he : ∀ j, (∫ ω, rowDifference s links d z z' j ω ^ 2
    ∂sea s.reference μ links s.mass) ≤ (M j)^2)

include hl hp hr hW hR hz hM hi he

theorem common_exception {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Set Ω, MeasurableSet S ∧
      (sea s.reference μ links s.mass).real S ≤
        rowFactor s d W R * (∑ j, M j) / ε ∧
      ∀ ω ∉ S, gaugeDensity s.reference.beta (links ω) ≠ 0 →
      ∀ (k : Plan d → Ω → ℝ → Fin (2*d) → Fin (2*d) → Bool × Bool)
        (cell : Plan d → Ω → (Fin d → ℝ) → τ)
        (w : Plan d → Ω → (Fin d → ℝ) → ℂ) (t : Ω → Finset τ),
      (∀ p ∈ plans d, ∀ f ∈ Fintype.piFinset (fun _ : Fin d => heights (links ω)),
        cell p ω f ∈ t ω) →
      (∀ p ∈ plans d, ∀ f ∈ Fintype.piFinset (fun _ : Fin d => heights (links ω)),
        ‖w p ω f‖ ≤ W) →
      flagError s links d z z' k cell w t ω < ε := by
  let ν := sea s.reference μ links s.mass
  let A := rowEnvelope s links d z z' W R
  let S := {ω | ε ≤ A ω}
  have h0 : 0 ≤ᵐ[ν] A := Filter.Eventually.of_forall fun _ =>
    mul_nonneg (factor_nonneg s d hW hR) (sum_nonneg fun _ _ => size_nonneg _)
  obtain ⟨ha,hb⟩ := envelope_integral s μ links d z z' hl hp hr hW hR M hM hi he
  refine ⟨toMeasurable ν S, measurableSet_toMeasurable _ _, ?_, ?_⟩
  · apply (le_div_iff₀' hε).mpr
    rw [measureReal_def, measure_toMeasurable]
    exact (mul_meas_ge_le_integral_of_nonneg h0 ha ε).trans hb
  · intro ω hω had k cell w t hc hw
    exact (dominates s links d z z' hr hW ω had (hz ω had) k cell w t hc hw).trans_lt
      (lt_of_not_ge fun h => hω (subset_toMeasurable ν S h))

variable (k : Plan d → Ω → ℝ → Fin (2*d) → Fin (2*d) → Bool × Bool)
  (cell : Plan d → Ω → (Fin d → ℝ) → τ)
  (w : Plan d → Ω → (Fin d → ℝ) → ℂ) (t : Ω → Finset τ)
  (hc : ∀ ω, gaugeDensity s.reference.beta (links ω) ≠ 0 →
    ∀ p ∈ plans d, ∀ f ∈ Fintype.piFinset (fun _ : Fin d => heights (links ω)),
      cell p ω f ∈ t ω)
  (hw : ∀ ω, gaugeDensity s.reference.beta (links ω) ≠ 0 →
    ∀ p ∈ plans d, ∀ f ∈ Fintype.piFinset (fun _ : Fin d => heights (links ω)),
      ‖w p ω f‖ ≤ W)

include hc hw

theorem measured_read {E : Type*} [NormedAddCommGroup E]
    (Y : Ω → E) (hm : AEStronglyMeasurable Y (sea s.reference μ links s.mass))
    (hy : ∀ ω, gaugeDensity s.reference.beta (links ω) ≠ 0 →
      ‖Y ω‖ ≤ flagError s links d z z' k cell w t ω) :
    Integrable Y (sea s.reference μ links s.mass) ∧
    (∫ ω, ‖Y ω‖ ∂sea s.reference μ links s.mass) ≤ rowFactor s d W R * ∑ j, M j := by
  obtain ⟨ha,hb⟩ := envelope_integral s μ links d z z' hl hp hr hW hR M hM hi he
  have h : ∀ᵐ ω ∂sea s.reference μ links s.mass, ‖Y ω‖ ≤ rowEnvelope s links d z z' W R ω := by
    filter_upwards [stage_admitted s μ links hl] with ω had
    exact (hy ω had).trans
      (dominates s links d z z' hr hW ω had (hz ω had) k cell w t (hc ω had) (hw ω had))
  have hY := ha.mono' hm h
  exact ⟨hY,(integral_mono_ae hY.norm ha h).trans hb⟩

theorem sparse_rows (ht : AEStronglyMeasurable
    (flagError s links d z z' k cell w t)
      (sea s.reference μ links s.mass)) :
    Integrable (flagError s links d z z' k cell w t)
      (sea s.reference μ links s.mass) ∧
    (∫ ω, flagError s links d z z' k cell w t ω
      ∂sea s.reference μ links s.mass) ≤ rowFactor s d W R * ∑ j, M j := by
  have hn (ω : Ω) : ‖flagError s links d z z' k cell w t ω‖ =
      flagError s links d z z' k cell w t ω :=
    (Real.norm_eq_abs _).trans (abs_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _))
  have h := measured_read s μ links d z z' hl hp hr hW hR hz M hM hi he
    k cell w t hc hw _ ht (fun ω _ => (hn ω).le)
  simpa only [hn] using h

#print axioms XuGap.PositiveHistory.common_exception
#print axioms XuGap.PositiveHistory.measured_read
#print axioms XuGap.PositiveHistory.sparse_rows

end XuGap.PositiveHistory
