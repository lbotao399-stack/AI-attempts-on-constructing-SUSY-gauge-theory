import ChargeLimit.TurnComplex

/-! One holomorphic neighborhood for all three coordinates and all color entries. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.ComplexLink

open Matrix
open Tree (Vec Mat)
variable {i j a b : Fin 3} {z : ℂ} {v : Vec}

def entries (u : Triple) : Fin 3 → Fin 3 → ℂ := fun a b => color u a b

@[fun_prop] lemma diff_axis (a : Fin 3) : Differentiable ℂ (axis a) := by
  unfold axis
  fun_prop

lemma diff_color (a b : Fin 3) : Differentiable ℂ (fun u => color u a b) := by
  have hp : Differentiable ℂ plus := by
    unfold plus
    fun_prop
  have hm : Differentiable ℂ minus := by
    unfold minus
    fun_prop
  simp only [color,Matrix.of_apply,Matrix.trace,Matrix.diag_apply]
  fun_prop

lemma diff : Differentiable ℂ entries :=
  differentiable_pi.mpr fun a => differentiable_pi.mpr fun b => diff_color a b

lemma diff_ray (v : Vec) : Differentiable ℂ (ray v) := by unfold ray; fun_prop

lemma ray_norm (v : Vec) (z : ℂ) : ‖ray v z‖ ≤ ‖v‖ * ‖z‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro a
  rw [ray,norm_mul,Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (norm_le_pi_norm v a) (norm_nonneg _)

theorem local_bound :
    ∃ d K : ℝ, 0 < d ∧ 0 < K ∧ ∀ u : Triple, ‖u‖ < d → ∀ a b,
      ‖(color u - 1) a b‖ ≤ K * ‖u‖ := by
  obtain ⟨K,hK,h⟩ := (diff (0:Triple)).isBigO_sub.exists_pos
  obtain ⟨d,hd,hd'⟩ := Metric.mem_nhds_iff.mp h.bound
  refine ⟨d,K,hd,hK,fun u hu a b => ?_⟩
  have he := hd' (show u ∈ ball (0:Triple) d by simpa using hu)
  change ‖entries u - entries 0‖ ≤ K * ‖u-0‖ at he
  rw [sub_zero] at he
  have ht := (norm_le_pi_norm ((entries u - entries 0) a) b).trans
    ((norm_le_pi_norm (entries u - entries 0) a).trans he)
  simpa only [Pi.sub_apply,entries,color_zero,Matrix.sub_apply] using ht

end ChargeLimit.ComplexLink
