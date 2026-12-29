import CriticalMean

/-! Absolute values of the original positive-sea spectral coefficients.
The mask and the reporting cells can be joint functions of all heights. -/

noncomputable section
open MeasureTheory Finset Overlap.SeaMass XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.PositiveHistory
set_option maxHeartbeats 1800000

variable {Ω τ : Type*} [MeasurableSpace Ω] [DecidableEq τ]
  (s : ActualU1ResidualStage) (μ : Measure Ω)
  (links : Ω → s.reference.gaugeConfig) (d : ℕ)
  (z : Ω → Fin (2*d) → s.reference.slots → ℂ)
  (k : Plan d → Ω → ℝ → Fin (2*d) → Fin (2*d) → Bool × Bool)
  (cell : Plan d → Ω → (Fin d → ℝ) → τ)
  (g : Plan d → Ω → (Fin d → ℝ) → ℂ) (t : Ω → Finset τ)
  (w : Plan d → Ω → Fin d → ℝ → ℝ) (I : Finset (Fin d × Fin d))

def valuePlan (p : Plan d) (ω : Ω) (b : τ) :=
  groupedValue (heights (links ω)) (cell p ω) (g p ω) (flagged s links d z k p ω) b

theorem integrated_plan (hl : Measurable links) (hr : 0 < s.rho)
    (p : Plan d) (hi : ∀ e ∈ I, e.1 ≠ e.2)
    {W R L E : ℝ} (hW : 0 ≤ W) (hL : 0 ≤ L)
    (hz : ∀ᵐ ω ∂sea s.reference μ links s.mass, ∀ j, rowSize (z ω j) ≤ R)
    (hw : ∀ ω i, ∀ c ∈ heights (links ω), 0 ≤ w p ω i c ∧ w p ω i c ≤ L*c)
    (hc : ∀ ω, ∀ f ∈ Fintype.piFinset (fun _ : Fin d => heights (links ω)),
      cell p ω f ∈ t ω)
    (hg : ∀ ω, ∀ f ∈ Fintype.piFinset (fun _ : Fin d => heights (links ω)),
      ‖g p ω f‖ ≤ W * ∑ e ∈ I, outsideTwo (w p ω) e f)
    (hf : ∀ j, Integrable (fun ω => strength s links (fun a => z a j) ω ^ 2)
      (sea s.reference μ links s.mass))
    (he : ∀ j, (∫ ω, strength s links (fun a => z a j) ω ^ 2
      ∂sea s.reference μ links s.mass) ≤ E)
    (hm : AEStronglyMeasurable
      (fun ω => ∑ b ∈ t ω, ‖valuePlan s links d z k cell g p ω b‖)
      (sea s.reference μ links s.mass)) :
    Integrable (fun ω => ∑ b ∈ t ω, ‖valuePlan s links d z k cell g p ω b‖)
      (sea s.reference μ links s.mass) ∧
    (∫ ω, ∑ b ∈ t ω, ‖valuePlan s links d z k cell g p ω b‖
      ∂sea s.reference μ links s.mass) ≤ W * R^2 * (L * R^2)^(d-2) * (I.card * E) := by
  choose pos hpos using marked_position s links d z k hr p
  let F := fun (i : Fin d) => strength s links (fun a => z a (pos i))
  refine two_mean _ I _ F (by positivity) hm (fun i => hf (pos i)) (fun i => he (pos i)) ?_
  filter_upwards [stage_admitted s μ links hl,hz] with ω had hrow
  refine ⟨sum_nonneg fun _ _ => norm_nonneg _,?_⟩
  have H (i) := hpos i ω had R L hL hrow (w p ω i) (hw ω i)
  refine (adaptive_cells (heights (links ω)) (t ω) (cell p ω) (g p ω)
    (flagged s links d z k p ω) (w p ω) I hi hW (fun i c h => (hw ω i c h).1)
    (fun i => (H i).2) (hc ω) (hg ω)).trans ?_
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro e _
  have ha := (H e.1).1
  have hb := (H e.2).1
  have h0 := sum_nonneg (s := heights (links ω))
    (f := fun c => ‖flagged s links d z k p ω e.1 c‖) fun _ _ => norm_nonneg _
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul ha hb (sum_nonneg fun _ _ => norm_nonneg _) (h0.trans ha)) (by positivity)) hW).trans_eq ?_
  unfold F
  ring

theorem integrated_value (hl : Measurable links) (hr : 0 < s.rho)
    (hi : ∀ e ∈ I, e.1 ≠ e.2)
    {W R L E : ℝ} (hW : 0 ≤ W) (hL : 0 ≤ L)
    (hz : ∀ᵐ ω ∂sea s.reference μ links s.mass, ∀ j, rowSize (z ω j) ≤ R)
    (hw : ∀ p ∈ plans d, ∀ ω i, ∀ c ∈ heights (links ω), 0 ≤ w p ω i c ∧ w p ω i c ≤ L*c)
    (hc : ∀ p ∈ plans d, ∀ ω, ∀ f ∈ Fintype.piFinset (fun _ : Fin d => heights (links ω)),
      cell p ω f ∈ t ω)
    (hg : ∀ p ∈ plans d, ∀ ω, ∀ f ∈ Fintype.piFinset (fun _ : Fin d => heights (links ω)),
      ‖g p ω f‖ ≤ W * ∑ e ∈ I, outsideTwo (w p ω) e f)
    (hf : ∀ j, Integrable (fun ω => strength s links (fun a => z a j) ω ^ 2)
      (sea s.reference μ links s.mass))
    (he : ∀ j, (∫ ω, strength s links (fun a => z a j) ω ^ 2
      ∂sea s.reference μ links s.mass) ≤ E)
    (hm : ∀ p ∈ plans d, AEStronglyMeasurable
      (fun ω => ∑ b ∈ t ω, ‖valuePlan s links d z k cell g p ω b‖)
      (sea s.reference μ links s.mass))
    (ht : AEStronglyMeasurable
      (fun ω => ∑ b ∈ t ω, ‖∑ p ∈ plans d, valuePlan s links d z k cell g p ω b‖)
      (sea s.reference μ links s.mass)) :
    Integrable (fun ω => ∑ b ∈ t ω, ‖∑ p ∈ plans d, valuePlan s links d z k cell g p ω b‖)
      (sea s.reference μ links s.mass) ∧
    (∫ ω, ∑ b ∈ t ω, ‖∑ p ∈ plans d, valuePlan s links d z k cell g p ω b‖
      ∂sea s.reference μ links s.mass) ≤
      (plans d).card * (W * R^2 * (L * R^2)^(d-2) * (I.card * E)) := by
  have h (p) (hp : p ∈ plans d) := integrated_plan s μ links d z k cell g t w I
    hl hr p hi hW hL hz (hw p hp) (hc p hp) (hg p hp) hf he (hm p hp)
  have a := pattern_integral (sea s.reference μ links s.mass) (plans d) t
    (valuePlan s links d z k cell g) (fun _ => W * R^2 * (L * R^2)^(d-2) * (I.card * E))
    (fun p hp => (h p hp).1) (fun p hp => (h p hp).2) ht
  simpa only [sum_const,nsmul_eq_mul] using a

#print axioms XuGap.PositiveHistory.integrated_plan
#print axioms XuGap.PositiveHistory.integrated_value

end XuGap.PositiveHistory
