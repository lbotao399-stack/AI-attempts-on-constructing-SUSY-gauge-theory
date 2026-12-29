import SeaFlags

/-! One integrable majorant independent of every spectral partition,
mask and choice of output cells. No spectral sum appears in the majorant. -/

noncomputable section
open Finset MeasureTheory Overlap.SeaMass XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.PositiveHistory
set_option maxHeartbeats 1400000

variable {Ω τ : Type*} [MeasurableSpace Ω] [DecidableEq τ]
  (s : ActualU1ResidualStage) (μ : Measure Ω)
  (links : Ω → s.reference.gaugeConfig) (d : ℕ)
  (z z' : Ω → Fin (2*d) → s.reference.slots → ℂ)

def rowFactor (s : ActualU1ResidualStage) (d : ℕ) (W R : ℝ) : ℝ :=
  (plans d).card * W * R * (R^2 / s.mass)^(d-1)

def rowEnvelope (W R : ℝ) (ω : Ω) : ℝ :=
  rowFactor s d W R * ∑ j, rowDifference s links d z z' j ω

theorem factor_nonneg {W R : ℝ} (hW : 0 ≤ W) (hR : 0 ≤ R) :
    0 ≤ rowFactor s d W R := by
  have := residual_mass_nonneg s
  unfold rowFactor
  positivity

def flagError (k : Plan d → Ω → ℝ → Fin (2*d) → Fin (2*d) → Bool × Bool)
    (cell : Plan d → Ω → (Fin d → ℝ) → τ)
    (w : Plan d → Ω → (Fin d → ℝ) → ℂ) (t : Ω → Finset τ) :=
  variation d (heights ∘ links) cell w (flagged s links d z k) (flagged s links d z' k) t

omit [MeasurableSpace Ω] in
theorem dominates (hr : 0 < s.rho)
    {W R : ℝ} (hW : 0 ≤ W)
    (ω : Ω) (ha : gaugeDensity s.reference.beta (links ω) ≠ 0)
    (hz : ∀ j, rowSize (z ω j) ≤ R ∧ rowSize (z' ω j) ≤ R)
    (k : Plan d → Ω → ℝ → Fin (2*d) → Fin (2*d) → Bool × Bool)
    (cell : Plan d → Ω → (Fin d → ℝ) → τ)
    (w : Plan d → Ω → (Fin d → ℝ) → ℂ) (t : Ω → Finset τ)
    (hc : ∀ p ∈ plans d, ∀ f ∈ Fintype.piFinset (fun _ : Fin d => heights (links ω)),
      cell p ω f ∈ t ω)
    (hw : ∀ p ∈ plans d, ∀ f ∈ Fintype.piFinset (fun _ : Fin d => heights (links ω)),
      ‖w p ω f‖ ≤ W) :
    flagError s links d z z' k cell w t ω ≤
      rowEnvelope s links d z z' W R ω := by
  let x := flagged s links d z k
  let y := flagged s links d z' k
  let A := R * ∑ j, rowDifference s links d z z' j ω
  let P := (R^2 / s.mass)^(d-1)
  have hP : 0 ≤ P := pow_nonneg (div_nonneg (sq_nonneg R) (residual_mass_nonneg s)) _
  calc
    _ ≤ ∑ b ∈ t ω, ∑ p ∈ plans d,
        ‖binDelta d (heights ∘ links) cell w x y p ω b‖ :=
      sum_le_sum fun _ _ => norm_sum_le _ _
    _ ≤ ∑ _p ∈ plans d, W * (A * P) := by
      rw [sum_comm]
      apply sum_le_sum
      intro p hp
      refine (resolution_cost (heights (links ω)) (t ω) (cell p ω) (w p ω)
        (x p ω) (y p ω) W (hc p hp) (hw p hp)).trans (mul_le_mul_of_nonneg_left ?_ hW)
      refine (single_envelope _ _ _
        (flagged_cap s links d z k hr p ω ha (fun j => (hz j).1))
        (flagged_cap s links d z' k hr p ω ha (fun j => (hz j).2))).trans ?_
      exact mul_le_mul_of_nonneg_right (flagged_prices s links d z z' k hr ω ha hz p) hP
    _ = _ := by
      rw [sum_const,nsmul_eq_mul]
      unfold rowEnvelope rowFactor A P
      ring

theorem row_mean (ν : Measure Ω) [IsProbabilityMeasure ν] (F : Ω → ℝ)
    (h : ∀ ω, 0 ≤ F ω) {M : ℝ} (hM : 0 ≤ M)
    (hi : Integrable (fun ω => F ω ^ 2) ν)
    (he : (∫ ω, F ω ^ 2 ∂ν) ≤ M^2) :
    Integrable F ν ∧ (∫ ω, F ω ∂ν) ≤ M := by
  have hm : AEStronglyMeasurable F ν := by
    have h' := Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable
    simpa only [Function.comp_def,Real.sqrt_sq (h _)] using h'
  rcases hM.eq_or_lt with h0|hp
  · subst M
    have hsq := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (F ω)) hi).mp
      (le_antisymm (by simpa using he) (integral_nonneg fun ω => sq_nonneg (F ω)))
    have hz : F =ᵐ[ν] 0 := by
      filter_upwards [hsq] with ω hx
      simpa using hx
    exact ⟨(integrable_zero _ _ ν).congr hz.symm, by rw [integral_congr_ae hz]; simp⟩
  · obtain ⟨h1,h2⟩ := paired_mean ν F F F (show 0 ≤ (1:ℝ)/2 by norm_num) hp hm
      (Filter.Eventually.of_forall fun ω => ⟨h ω,by linarith⟩) hi hi he he
    exact ⟨h1,by linarith⟩

theorem envelope_integral (hl : Measurable links)
    (hp : Measure.map links μ = linkMeasure s.reference.geometry.n) (hr : 0 < s.rho)
    {W R : ℝ} (hW : 0 ≤ W) (hR : 0 ≤ R)
    (M : Fin (2*d) → ℝ) (hM : ∀ j, 0 ≤ M j)
    (hi : ∀ j, Integrable (fun ω => rowDifference s links d z z' j ω ^ 2)
      (sea s.reference μ links s.mass))
    (he : ∀ j, (∫ ω, rowDifference s links d z z' j ω ^ 2
      ∂sea s.reference μ links s.mass) ≤ (M j)^2) :
    Integrable (rowEnvelope s links d z z' W R) (sea s.reference μ links s.mass) ∧
    (∫ ω, rowEnvelope s links d z z' W R ω ∂sea s.reference μ links s.mass) ≤
      rowFactor s d W R * ∑ j, M j := by
  letI := stage_probability s μ links hl hp hr
  have a (j) := row_mean _ (rowDifference s links d z z' j)
    (fun _ => size_nonneg _) (hM j) (hi j) (he j)
  unfold rowEnvelope
  refine ⟨(integrable_finset_sum _ (fun j _ => (a j).1)).const_mul _,?_⟩
  rw [integral_const_mul,integral_finset_sum _ (fun j _ => (a j).1)]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => (a j).2) (factor_nonneg s d hW hR)

#print axioms XuGap.PositiveHistory.factor_nonneg
#print axioms XuGap.PositiveHistory.dominates
#print axioms XuGap.PositiveHistory.row_mean
#print axioms XuGap.PositiveHistory.envelope_integral

end XuGap.PositiveHistory
