import ChargeLimit.GLZone

/-! A continuous radial chart for the fixed physical momentum cube at mass one over L. -/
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

def radius (L : ℝ) (x : Space) := max L⁻¹ ‖x‖
def rel (L : ℝ) (x : Space) := (L * radius L x)⁻¹
def ray (L : ℝ) (x : Space) := (radius L x)⁻¹ • x
def point (L : ℝ) (x : Space) : Base := (radius L x,rel L x,ray L x)

lemma rad_pos (hp : 0 < L) (x : Space) : 0 < radius L x :=
  lt_of_lt_of_le (inv_pos.mpr hp) (le_max_left _ _)

lemma rad_ge (L : ℝ) (x : Space) : ‖x‖ ≤ radius L x := le_max_right _ _

lemma rad_rel (hL : 0 < L) (x : Space) : radius L x * rel L x = 1/L := by
  have h := rad_pos hL x
  unfold rel
  field_simp

lemma ray_eq (hL : 0 < L) (x : Space) : radius L x • ray L x = x := by
  rw [ray,smul_inv_smul₀ (rad_pos hL x).ne']

lemma ray_norm (hL : 0 < L) (x : Space) : ‖ray L x‖ ≤ 1 := by
  have hr := rad_pos hL x
  rw [ray,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr,mul_one]
  exact rad_ge _ _

lemma rel_mem (hL : 0 < L) (x : Space) : rel L x ∈ Icc 0 1 := by
  have h : 1 ≤ L * radius L x := by
    rw [mul_comm]
    exact (inv_le_iff_one_le_mul₀ hL).mp (le_max_left _ _)
  exact ⟨inv_nonneg.mpr (zero_le_one.trans h),inv_le_one_of_one_le₀ h⟩

lemma point_active (hL : 0 < L) (x : Space) :
    rel L x = 1 ∨ ‖ray L x‖ = 1 := by
  rcases le_total L⁻¹ ‖x‖ with h|h
  · right
    rw [ray,radius,max_eq_right h]
    exact unit_norm (ne_of_gt (lt_of_lt_of_le (inv_pos.mpr hL) h))
  left
  rw [rel,radius,max_eq_left h,mul_inv_cancel₀ hL.ne',inv_one]

end ChargeLimit.VectorLoop
