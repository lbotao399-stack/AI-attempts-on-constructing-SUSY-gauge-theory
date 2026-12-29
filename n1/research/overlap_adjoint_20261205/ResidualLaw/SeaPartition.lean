import ResidualLaw.SeaTensor

/-! Joint masks, arbitrary finite coarsenings and bounded external
coefficients. The cell of every assignment may depend on all its
entries and on the same gauge configuration. -/
noncomputable section
open Finset MeasureTheory
open scoped Matrix BigOperators
namespace XuGap
open OriginalMeasure OriginalMeasure.Occupied ActualFiniteSU2OverlapU01
set_option maxHeartbeats 3600000
set_option maxRecDepth 5900
variable (r : ActualU1FiniteRegulator) {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)

variable {ι : Type} [LinearOrder ι] [Fintype ι] {κ : Type} [Fintype κ]
    (F : r.gaugeConfig → (ι → ℝ) → ℂ)
    (C : r.gaugeConfig → (ι → ℝ) → κ → ℂ)

def sea_group (U : r.gaugeConfig) (k : κ) : ℂ :=
  ∑ σ ∈ Fintype.piFinset (fun _ : ι => heights r U), C U σ k * F U σ

theorem sea_group_bound (U : r.gaugeConfig) {W : ℝ}
    (hc : ∀ σ ∈ Fintype.piFinset (fun _ : ι => heights r U), ∑ k, ‖C U σ k‖ ≤ W) :
    (∑ k, ‖sea_group r F C U k‖) ≤ W * sea_joint_abs r F U := by
  calc
    _ ≤ ∑ k, ∑ σ ∈ Fintype.piFinset (fun _ : ι => heights r U), ‖C U σ k * F U σ‖ :=
      sum_le_sum fun _ _ => norm_sum_le _ _
    _ ≤ _ := by
      rw [sum_comm,sea_joint_abs,mul_sum]
      refine sum_le_sum fun σ hσ => ?_
      simp only [norm_mul,← sum_mul]
      exact mul_le_mul_of_nonneg_right (hc _ hσ) (norm_nonneg _)

variable (hf : ∀ z : r.gaugeConfig → ι → ℝ, Measurable z → Measurable fun U => F U (z U))
    (hb : ∀ (k : κ) (z : r.gaugeConfig → ι → ℝ), Measurable z →
      Measurable fun U => C U (z U) k)

include hf hb in
omit [Fintype κ] in
theorem sea_group_borel (k : κ) :
    Measurable (fun U => sea_group r F C U k) :=
  sea_assignment_borel r (fun U σ => C U σ k * F U σ)
    fun z hz => (hb k z hz).mul (hf z hz)

include hm hm1 hf hb in
theorem sea_group_cost {A W : ℝ} (hw : 0 ≤ W)
    (hc : ∀ U, gaugeDensity r.beta U ≠ 0 →
      ∀ σ ∈ Fintype.piFinset (fun _ : ι => heights r U), ∑ k, ‖C U σ k‖ ≤ W)
    (h : SeaCost r m (sea_joint_abs r F) A) :
    SeaCost r m (fun U => ∑ k, ‖sea_group r F C U k‖) (W*A) :=
  SeaCost.dom hm hm1 (h.scale hw) (fun _ => sum_nonneg fun _ _ => norm_nonneg _)
    (Finset.measurable_sum _ fun k _ => (sea_group_borel r F C hf hb k).norm)
    fun U hU => sea_group_bound r F C U (hc U hU)

variable [DecidableEq κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (w : r.gaugeConfig → (ι → ℝ) → ℂ) (p : r.gaugeConfig → (ι → ℝ) → κ)

def sea_mask (U : r.gaugeConfig) (σ : ι → ℝ) (k : κ) : ℂ :=
  if p U σ = k then w U σ else 0

include hm hm1 hf in
theorem sea_mask_cost {A W : ℝ} (hw : 0 ≤ W)
    (bw : ∀ z : r.gaugeConfig → ι → ℝ, Measurable z → Measurable fun U => w U (z U))
    (bp : ∀ z : r.gaugeConfig → ι → ℝ, Measurable z → Measurable fun U => p U (z U))
    (hc : ∀ U, gaugeDensity r.beta U ≠ 0 →
      ∀ σ ∈ Fintype.piFinset (fun _ : ι => heights r U), ‖w U σ‖ ≤ W)
    (h : SeaCost r m (sea_joint_abs r F) A) :
    SeaCost r m (fun U => ∑ k, ‖sea_group r F (sea_mask r w p) U k‖) (W*A) := by
  refine sea_group_cost r hm hm1 F (sea_mask r w p) hf ?_ hw ?_ h
  · exact fun k z hz => Measurable.ite ((bp z hz) (measurableSet_singleton k))
      (bw z hz) measurable_const
  · intro U hU σ hσ
    simpa [sea_mask,apply_ite norm] using hc U hU σ hσ

#print axioms XuGap.sea_group
#print axioms XuGap.sea_group_bound
#print axioms XuGap.sea_group_borel
#print axioms XuGap.sea_group_cost
#print axioms XuGap.sea_mask
#print axioms XuGap.sea_mask_cost
end XuGap
