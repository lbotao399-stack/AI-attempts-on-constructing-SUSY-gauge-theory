import Heights
import Assembly
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Integrate the sharp error on a genuine history measure. The height set,
cell map and coefficient of each assignment may all depend on that history. -/

noncomputable section
open MeasureTheory Finset Overlap.SeaMass
namespace XuGap.PositiveHistory
set_option maxHeartbeats 800000

variable {Ω ι α β τ : Type*} [MeasurableSpace Ω]
  [DecidableEq ι] [Fintype ι] [DecidableEq β]

/-- The same cell and weight act on the two readings. The weight can remove
individual assignments before grouping. -/
def resolved (s : Finset α) (t : Finset β) (cell : (ι → α) → β)
    (w : (ι → α) → ℂ) (x y : ι → α → ℂ) : ℝ :=
  ∑ b ∈ t, ‖∑ f ∈ Fintype.piFinset (fun _ : ι => s) with cell f = b,
    w f * ((∏ i, x i (f i)) - ∏ i, y i (f i))‖

theorem resolution_nonneg (s : Finset α) (t : Finset β) (cell : (ι → α) → β)
    (w : (ι → α) → ℂ) (x y : ι → α → ℂ) :
    0 ≤ resolved s t cell w x y :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem resolution_cost (s : Finset α) (t : Finset β) (cell : (ι → α) → β)
    (w : (ι → α) → ℂ) (x y : ι → α → ℂ) (W : ℝ)
    (hc : ∀ f ∈ Fintype.piFinset (fun _ : ι => s), cell f ∈ t)
    (hw : ∀ f ∈ Fintype.piFinset (fun _ : ι => s), ‖w f‖ ≤ W) :
    resolved s t cell w x y ≤ W * summed s x y := by
  let e := fun f : ι → α => (∏ i, x i (f i)) - ∏ i, y i (f i)
  calc
    _ ≤ ∑ b ∈ t, ∑ f ∈ Fintype.piFinset (fun _ : ι => s) with cell f = b,
        ‖w f * e f‖ := sum_le_sum fun _ _ => norm_sum_le _ _
    _ = ∑ f ∈ Fintype.piFinset (fun _ : ι => s), ‖w f * e f‖ :=
      sum_fiberwise_of_maps_to hc _
    _ ≤ W * summed s x y := by
      rw [summed, mul_sum]
      apply sum_le_sum
      intro f hf
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hw f hf) (norm_nonneg _)

/-- Bounds are on the original measure. Only one line pays an integrated
difference. All other lines may depend on the same history. -/
theorem history_variation (μ : Measure Ω)
    (s : Ω → Finset α) (t : Ω → Finset β) (cell : Ω → (ι → α) → β)
    (w : Ω → (ι → α) → ℂ) (x y : Ω → ι → α → ℂ) {W B E : ℝ}
    (hW : 0 ≤ W) (hB : 0 ≤ B)
    (hc : ∀ ω, ∀ f ∈ Fintype.piFinset (fun _ : ι => s ω), cell ω f ∈ t ω)
    (hw : ∀ ω, ∀ f ∈ Fintype.piFinset (fun _ : ι => s ω), ‖w ω f‖ ≤ W)
    (hb : ∀ᵐ ω ∂μ, ∀ i, ∑ c ∈ s ω, (‖x ω i c‖ + ‖y ω i c‖) ≤ B)
    (hp : ∀ i, Integrable (fun ω => price (s ω) (x ω) (y ω) i) μ)
    (he : ∀ i, (∫ ω, price (s ω) (x ω) (y ω) i ∂μ) ≤ E)
    (hm : AEStronglyMeasurable
      (fun ω => resolved (s ω) (t ω) (cell ω) (w ω) (x ω) (y ω)) μ) :
    Integrable (fun ω => resolved (s ω) (t ω) (cell ω) (w ω) (x ω) (y ω)) μ ∧
    (∫ ω, resolved (s ω) (t ω) (cell ω) (w ω) (x ω) (y ω) ∂μ) ≤
      W * ((Fintype.card ι : ℝ) * E * B ^ (Fintype.card ι - 1)) := by
  let D := fun ω => resolved (s ω) (t ω) (cell ω) (w ω) (x ω) (y ω)
  let p := fun (i : ι) (ω : Ω) => price (s ω) (x ω) (y ω) i
  let K := B ^ (Fintype.card ι - 1)
  have hK : 0 ≤ K := pow_nonneg hB _
  have hmain : ∀ᵐ ω ∂μ, D ω ≤ W * ((∑ i, p i ω) * K) := by
    filter_upwards [hb] with ω hω
    exact (resolution_cost _ _ _ _ _ _ W (hc ω) (hw ω)).trans
      (mul_le_mul_of_nonneg_left (all_assignments _ _ _ hB hω) hW)
  have hi : Integrable (fun ω => W * ((∑ i, p i ω) * K)) μ :=
    ((integrable_finset_sum _ (fun i _ => hp i)).mul_const K).const_mul W
  have hD : Integrable D μ := by
    apply hi.mono' hm
    filter_upwards [hmain] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ D ω from resolution_nonneg _ _ _ _ _ _)]
    exact hω
  refine ⟨hD, (integral_mono_ae hD hi hmain).trans ?_⟩
  rw [integral_const_mul, integral_mul_const,
    integral_finset_sum _ (fun i _ => hp i)]
  apply mul_le_mul_of_nonneg_left _ hW
  apply mul_le_mul_of_nonneg_right _ hK
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    (sum_le_sum (s := univ) fun i _ => he i)

omit [DecidableEq β] in
/-- Finite signed assembly of contact patterns after pushing to the same
external tuple. Each pattern can have a different number of internal lines. -/
theorem pattern_integral (μ : Measure Ω) (T : Finset τ) (t : Ω → Finset β)
    (x : τ → Ω → β → ℂ) (E : τ → ℝ)
    (hi : ∀ i ∈ T, Integrable (fun ω => ∑ b ∈ t ω, ‖x i ω b‖) μ)
    (he : ∀ i ∈ T, (∫ ω, ∑ b ∈ t ω, ‖x i ω b‖ ∂μ) ≤ E i)
    (hm : AEStronglyMeasurable (fun ω => ∑ b ∈ t ω, ‖∑ i ∈ T, x i ω b‖) μ) :
    Integrable (fun ω => ∑ b ∈ t ω, ‖∑ i ∈ T, x i ω b‖) μ ∧
    (∫ ω, ∑ b ∈ t ω, ‖∑ i ∈ T, x i ω b‖ ∂μ) ≤ ∑ i ∈ T, E i := by
  have h (ω : Ω) : (∑ b ∈ t ω, ‖∑ i ∈ T, x i ω b‖) ≤
       ∑ i ∈ T, ∑ b ∈ t ω, ‖x i ω b‖ := by
    rw [sum_comm (s := T)]
    exact sum_le_sum fun _ _ => norm_sum_le _ _
  have hI := integrable_finset_sum T hi
  have hd : Integrable (fun ω => ∑ b ∈ t ω, ‖∑ i ∈ T, x i ω b‖) μ := by
    refine hI.mono' hm (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)]
    exact h ω
  refine ⟨hd,(integral_mono hd hI h).trans ?_⟩
  rw [integral_finset_sum T hi]
  exact sum_le_sum he

#print axioms XuGap.PositiveHistory.resolution_nonneg
#print axioms XuGap.PositiveHistory.resolution_cost
#print axioms XuGap.PositiveHistory.history_variation
#print axioms XuGap.PositiveHistory.pattern_integral

end XuGap.PositiveHistory
