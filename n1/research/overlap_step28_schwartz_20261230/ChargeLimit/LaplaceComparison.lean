import ChargeLimit.LaplaceReserve

/-! Uniform comparison of the uncut heat integral at a quarter of beta with the physical cutoff partition. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Laplace

open Haar (Links law)
open Force (chord)
open TreeHaar (Free fill read)
variable {E : Type} [Fintype E] {N : ℕ+} {r R : ℝ} {F G : Links E}

variable {V : GaugeField N} {U : GaugeField (N*2)} {β : ℝ} {c : SU2 → ℝ}

def constant (c : SU2 → ℝ) (N : ℕ+) := 2 * factor N * (5 : ℝ)^dim (Free N) / allowance c N

lemma constant_pos (hc : IsCutoff c) (N : ℕ+) : 0 < constant c N := by
  have := factor_pos N
  have := allowance_pos hc N
  unfold constant
  positivity

lemma scales (hδ : 0 < R) : ∀ᶠ β : ℝ in atTop, 0 < β ∧
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ β * r^2 = 1 := by
  have h : Tendsto (fun β : ℝ => Real.sqrt (β⁻¹)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜:=ℝ))
  filter_upwards [eventually_gt_atTop 0,h.eventually (gt_mem_nhds hδ)] with β hb ht
  exact ⟨hb,Real.sqrt (β⁻¹),by positivity,ht.le,by rw [Real.sq_sqrt (by positivity),mul_inv_cancel₀ hb.ne']⟩

theorem comparison (hc : IsCutoff c) (N : ℕ+) :
    ∀ᶠ β : ℝ in atTop, bulk N (β/4) ≤ constant c N * partition β c (1 : GaugeField N) := by
  obtain ⟨δ,hδ,h⟩ := reserve hc N
  filter_upwards [scales hδ] with β hβ
  obtain ⟨hb,r,hr,hδ',he⟩ := hβ
  have h1 := dyadic N (show 0 < β/4 by positivity) (show 0 < 2*r by positivity)
    (by linarith only [he])
  have h2 := doubling (Free N) hr (show (0:ℝ) < 2 by norm_num)
  norm_num at h2
  have hf := factor_pos N
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * factor N by positivity))
  apply h3.trans
  have hp := allowance_pos hc N
  apply le_trans _ (mul_le_mul_of_nonneg_left (h r hr hδ' β hb he) (constant_pos hc N).le)
  unfold constant
  exact le_of_eq (by field_simp)

end ChargeLimit.Laplace
