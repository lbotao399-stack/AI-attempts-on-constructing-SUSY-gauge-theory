import ChargeLimit.GLClipped

/-! The clipped coordinates stay inside the regular domain and separate after one linear dilation. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}
open Annulus (radial coord region)
variable {C D : ℝ} {P Q : Base → ℝ} {p : Base} {x y : Space}

lemma point_chart (hL : 1 ≤ L) (hx : x ∈ zone) : point L x ∈ chart := by
  have hp := zero_lt_one.trans_le hL
  have hb : radius L x ≤ 2*Real.pi := max_le ((inv_le_one_of_one_le₀ hL).trans
    (by linarith [Real.pi_gt_three])) (zone_radius hx)
  refine ⟨⟨(rad_pos hp x).le,hb⟩,rel_mem hp x,ray_norm hp x,point_active hp x,fun a => ?_⟩
  change |radius L x * (ray L x) a| ≤ Real.pi
  rw [← smul_eq_mul,← PiLp.smul_apply,ray_eq hp]
  exact hx a

lemma origin_chart (hL : 0 < L) (x : Space) :
    ((0:ℝ),rel L x,ray L x) ∈ chart :=
  ⟨⟨le_rfl,by positivity⟩,rel_mem hL x,ray_norm hL x,point_active hL x,
    fun _ => by simpa using Real.pi_pos.le⟩

lemma point_cont (hL : 0 < L) : Continuous (point L) := by
  have hr : Continuous (radius L) := continuous_const.max continuous_norm
  have ht := hr.inv₀ (fun x => (rad_pos hL x).ne')
  exact hr.prodMk (((continuous_const.mul hr).inv₀
    fun x => (mul_pos hL (rad_pos hL x)).ne').prodMk (ht.smul continuous_id))

lemma dilated_norm (hL : 0 < L) (x : Space) : ‖L • x‖ = L * ‖x‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hL]

lemma dilated_radius (hL : 0 < L) (x : Space) :
    radius 1 (L • x) = L * radius L x := by
  rw [radius,radius,dilated_norm hL,inv_one,mul_max_of_nonneg _ _ hL.le,mul_inv_cancel₀ hL.ne']

lemma dilated_ray (hL : 0 < L) (x : Space) : ray 1 (L • x) = ray L x := by
  rw [ray,ray,dilated_radius hL,mul_inv,smul_smul]
  congr 1
  field_simp

lemma dilated_rel (hL : 0 < L) (x : Space) : rel 1 (L • x) = rel L x := by
  rw [rel,one_mul,dilated_radius hL,rel]

end ChargeLimit.VectorLoop
