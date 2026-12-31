import ChargeLimit.DiskWeights

/-! Cauchy's formula as a bounded linear functional of a continuous
weight on the integration circle. -/
noncomputable section
open Filter Metric Complex
open scoped Topology ComplexConjugate Real
namespace ChargeLimit.Reflection
open Ordered
variable {R : ℝ} {z : ℂ} {f : ℂ → ℂ}

open Classical in
def onRim (w : Weight R) (x : ℂ) : ℂ :=
  if h : x ∈ sphere (0:ℂ) R then w ⟨x,h⟩ else 0

lemma onRim_apply (w : Weight R) {x : ℂ} (hx : x ∈ sphere (0:ℂ) R) :
    onRim w x = w ⟨x,hx⟩ := dif_pos hx

lemma onRim_continuous (w : Weight R) : ContinuousOn (onRim w) (sphere 0 R) := by
  rw [continuousOn_iff_continuous_restrict]
  have he : (sphere (0:ℂ) R).restrict (onRim w) = (w : Rim R → ℂ) :=
    funext fun x => onRim_apply w x.property
  rw [he]
  exact w.continuous

lemma rim_sub (hR : R < 1) : sphere (0:ℂ) R ⊆ disk :=
  sphere_subset_closedBall.trans (closedBall_subset_ball hR)

def integrate (hR : 0 ≤ R) (hu : R < 1) (hf : DifferentiableOn ℂ f disk) :
    Weight R →ₗ[ℂ] ℂ where
  toFun w := (2 * π * I : ℂ)⁻¹ • ∮ x in C((0:ℂ), R), onRim w x * f x
  map_add' u v := by
    have hc (w : Weight R) : CircleIntegrable (fun x => onRim w x * f x) 0 R :=
      ((onRim_continuous w).mul
      (hf.continuousOn.mono (rim_sub hu))).circleIntegrable hR
    have ha : (fun x => onRim (u+v) x * f x) =
        fun x => onRim u x * f x + onRim v x * f x := by
      funext x
      unfold onRim
      split <;> simp [add_mul]
    rw [ha,circleIntegral.integral_add (hc u) (hc v),smul_add]
  map_smul' a u := by
    have ha : (fun x => onRim (a • u) x * f x) =
        fun x => a • (onRim u x * f x) := by
      funext x
      unfold onRim
      split <;> simp [mul_assoc]
    rw [ha,circleIntegral.integral_smul,smul_comm,RingHom.id_apply]

lemma integrate_weight (hR : 0 ≤ R) (hu : R < 1) (hf : DifferentiableOn ℂ f disk)
    (hz : z ∈ ball (0:ℂ) R) : integrate hR hu hf (weight R z) = f z := by
  have hc := (hf.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hu))).diffContOnCl
  change (2 * π * I : ℂ)⁻¹ • (∮ x in C((0:ℂ), R), onRim (weight R z) x * f x) = _
  refine Eq.trans ?_ (hc.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hz)
  apply congrArg
  apply circleIntegral.integral_congr hR
  intro x hx
  simp only [onRim_apply _ hx,weight_apply hz,smul_eq_mul]

lemma integrate_le (hR : 0 ≤ R) (hu : R < 1) (hf : DifferentiableOn ℂ f disk)
    (w : Weight R) {M : ℝ} (hm : ∀ x ∈ sphere (0:ℂ) R, ‖f x‖ ≤ M) :
    ‖integrate hR hu hf w‖ ≤ R * (‖w‖ * M) := by
  apply circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR
  intro x hx
  rw [norm_mul,onRim_apply _ hx]
  exact mul_le_mul (w.norm_coe_le_norm _) (hm x hx) (norm_nonneg _) (norm_nonneg _)

end ChargeLimit.Reflection
