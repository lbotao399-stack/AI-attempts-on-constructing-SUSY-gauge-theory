import ChargeLimit.RimIntegral

/-! Simultaneous approximation at a point and its complex conjugate.
The real nodes allow the two formulas to have conjugate coefficients. -/
noncomputable section
open Filter Metric Complex
open scoped Topology ComplexConjugate
namespace ChargeLimit.Reflection
open Ordered
variable {R : ℝ} {z : ℂ}

lemma node_inside (h : 1/2 < R) (i : ℕ) : (node i:ℂ) ∈ ball 0 R := by
  rw [mem_ball,dist_zero_right,norm_real,Real.norm_eq_abs,abs_of_pos (node_pos i)]
  exact lt_of_le_of_lt (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2)
    (by linarith [Nat.cast_nonneg (α:=ℝ) i] : (2:ℝ) ≤ i + 1 + 1)) h

lemma node_unit (i : ℕ) : (node i:ℂ) ∈ disk := node_inside (by norm_num) i

lemma conj_inside (hz : z ∈ ball (0:ℂ) R) : conj z ∈ ball (0:ℂ) R := by
  simpa using hz

namespace Formula
variable (q : Formula)

def bar : Formula := ⟨q.indices,fun i => conj (q.coeff i)⟩

def sample (f : ℂ → ℂ) : ℂ := ∑ i ∈ q.indices, q.coeff i * f (node i)

lemma sample_eq (hR : 1/2 < R) (hu : R < 1) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f disk) :
    q.sample f = integrate (by linarith : 0 ≤ R) hu hf (q.sum R) := by
  simp only [sample,sum,map_sum,map_smul,smul_eq_mul,integrate_weight _ hu hf (node_inside hR _)]

lemma sample_bound (hR : 1/2 < R) (hu : R < 1) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f disk) {M : ℝ} (hm : ∀ x ∈ sphere (0:ℂ) R, ‖f x‖ ≤ M) :
    ‖q.sample f‖ ≤ R * (‖q.sum R‖ * M) := by
  rw [q.sample_eq hR hu hf]
  exact integrate_le _ _ _ _ hm

lemma sample_error (hR : 1/2 < R) (hu : R < 1) (hz : z ∈ ball (0:ℂ) R)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f disk)
    {M : ℝ} (hm : ∀ x ∈ sphere (0:ℂ) R, ‖f x‖ ≤ M) :
    ‖q.sample f - f z‖ ≤ R * (‖q.sum R - weight R z‖ * M) := by
  have h := integrate_le (by linarith : 0 ≤ R) hu hf (q.sum R - weight R z) hm
  rwa [map_sub,integrate_weight _ hu hf hz,← q.sample_eq hR hu hf] at h

lemma bar_bound (hR : 1/2 < R) (hz : z ∈ ball (0:ℂ) R) :
    ‖q.bar.sum R - weight R (conj z)‖ ≤ ‖q.sum R - weight R z‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro x
  let y : Rim R := ⟨conj x.val,by simp⟩
  have he : (q.bar.sum R - weight R (conj z)) x = conj ((q.sum R - weight R z) y) := by
    simp only [bar,sum,ContinuousMap.sub_apply,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
      smul_eq_mul,weight_apply (node_inside hR _),weight_apply hz,weight_apply (conj_inside hz),
      map_sub,map_sum,map_mul,map_inv₀,y,starRingEnd_self_apply,conj_ofReal]
  rw [he,norm_conj]
  exact ContinuousMap.norm_coe_le_norm _ _

end Formula
end ChargeLimit.Reflection
