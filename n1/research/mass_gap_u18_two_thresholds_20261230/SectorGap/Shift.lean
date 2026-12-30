import SectorGap.BoundedForm
import GoT.Lib.Deriv

/-!
# Translations of normalized dilates

The L¹ difference of the translates of a broad smearing tends to zero.
We use the integrable envelope of the first derivative from GoT.Band.
-/

noncomputable section

open scoped Topology
open MeasureTheory Set GoT GoT.Deriv Filter

namespace SectorGap.Local

def l1 (f : Test) : ℝ := ∫ x, ‖f x‖

theorem l1_nonneg (f : Test) : 0 ≤ l1 f := integral_nonneg fun _ => norm_nonneg _

theorem l1_tr (y : E4) (f : Test) : l1 (tr y f) = l1 f :=
  integral_sub_right_eq_self (fun x => ‖f x‖) y

theorem l1_scale (f : Test) {r : ℝ} (hr : 0 < r) : l1 (Point.scale r hr.ne' f) = l1 f := by
  have e := Measure.integral_comp_smul_of_nonneg (volume : Measure E4)
    (fun x => ‖f x‖) r (hR := hr.le)
  rw [show Module.finrank ℝ E4 = 4 by simp,smul_eq_mul] at e
  simp only [l1,Point.scale_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (pow_pos hr _),integral_const_mul,e,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero 4 hr.ne'),
    one_mul]

theorem l1_delta (f : Test) (y : E4) {r : ℝ} (hr : 0 < r) :
    l1 (tr y (Point.scale r hr.ne' f) - Point.scale r hr.ne' f) = l1 (tr (r • y) f - f) := by
  rw [← l1_scale (tr (r • y) f - f) hr]
  congr 1
  ext x
  simp only [SchwartzMap.sub_apply,SchwartzMap.compSubConstCLM_apply,Point.scale_apply,
    smul_sub,mul_sub]

theorem delta_bound (f : Test) : ∃ D : ℝ, ∀ x : E4, ‖x‖ ≤ 1 →
    l1 (tr x f - f) ≤ D * ‖x‖ := by
  obtain ⟨C,_,b⟩ := Band.fderiv_bound f
  let K := fun y : E4 => C * (1 + ‖y‖) ^ (-5 : ℝ)
  have ik : Integrable K := (integrable_one_add_norm (E := E4) (μ := volume)
    (r := 5) (by simp; norm_num)).const_mul C
  refine ⟨∫ y, K y,fun x hx => ?_⟩
  rw [← integral_mul_const]
  refine integral_mono ((tr x f - f).integrable.norm) (ik.mul_const _) fun y => ?_
  have bound (p : E4) (hp : p ∈ Metric.closedBall y 1) : ‖fderiv ℝ f p‖ ≤ K y := by
    rw [Metric.mem_closedBall,dist_comm,dist_eq_norm] at hp
    simpa [K] using b 0 (y-p) y (by simpa using hp)
  have ht := (convex_closedBall y (1 : ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => f.differentiableAt) bound (Metric.mem_closedBall_self zero_le_one)
    (show y-x ∈ Metric.closedBall y 1 by simpa [Metric.mem_closedBall,dist_eq_norm] using hx)
  simpa using ht

theorem delta_small (f : Test) (y : E4) :
    Tendsto (fun r : ℝ => l1 (tr (r • y) f - f)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨D,b⟩ := delta_bound f
  have h : Tendsto (fun r : ℝ => ‖r • y‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((continuous_id.smul (continuous_const (y := y))).norm).continuousWithinAt
      (x := (0 : ℝ)) (s := Ioi 0)).tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (by simpa using h.const_mul D)
    (.of_forall fun r => l1_nonneg _) ((h.eventually (ge_mem_nhds zero_lt_one)).mono fun _ => b _)

theorem Kernel.bound {F : Test → ℂ} {k : E4 → ℂ} (h : Kernel F k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f, ‖F f‖ ≤ C * l1 f := by
  obtain ⟨C,b⟩ := h.2.1
  refine ⟨C,(norm_nonneg _).trans (b 0),fun f => ?_⟩
  rw [h.2.2,l1,← integral_const_mul]
  refine norm_integral_le_of_norm_le (f.integrable.norm.const_mul _)
    (.of_forall fun x => ?_)
  rw [norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (b x) (norm_nonneg _)

end SectorGap.Local

#print axioms SectorGap.Local.delta_small
