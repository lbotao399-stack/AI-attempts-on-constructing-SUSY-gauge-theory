import XuGap.AngularMonomial

/-!
# Angular moments controlled by the integrated absolute remainder

The scaling factor allows a relative displacement before testing.
The integral estimate needs no uniform pointwise constant.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate
namespace XuGap
attribute [local instance] sphere_compact

variable {n m : ℕ} {D : Submodule ℂ AngleTest}
variable (ρ : SphereLaw) (M : ℝ → AngleTest) (a : ℝ → ℂ)

def SphereLaw.smallTests : Submodule ℂ AngleTest where
  carrier := {h | Tendsto (fun t => a t * ρ.moment (M t) h) atTop (𝓝 0)}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    have e : Tendsto (fun t => a t * ρ.moment (M t) x) atTop (𝓝 0) := hx
    have f : Tendsto (fun t => a t * ρ.moment (M t) y) atTop (𝓝 0) := hy
    simpa only [mem_setOf_eq,map_add,mul_add,zero_add] using e.add f
  smul_mem' := by
    intro c x hx
    have e : Tendsto (fun t => a t * ρ.moment (M t) x) atTop (𝓝 0) := hx
    simp only [mem_setOf_eq,map_smul,smul_eq_mul,mul_left_comm (a _) c]
    simpa only [mul_zero] using e.const_mul c

theorem SphereLaw.cost_integral (u h : AngleTest) :
    ‖ρ.moment u h‖ ≤ (∫ ω, ‖u ω‖ ∂ρ.μ) * ‖h‖ := by
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le ((ρ.integrable u.continuous.norm).mul_const _)
  filter_upwards with ω
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h.norm_coe_le_norm _) (norm_nonneg _)

theorem SphereLaw.smallTests_of_L1
    (h : Tendsto (fun t => ‖a t‖ * ∫ ω, ‖M t ω‖ ∂ρ.μ) atTop (𝓝 0)) (k : AngleTest) :
    k ∈ ρ.smallTests M a := by
  change Tendsto (fun t => a t * ρ.moment (M t) k) atTop (𝓝 0)
  have b := h.mul_const ‖k‖
  rw [zero_mul] at b
  apply squeeze_zero_norm _ b
  intro t
  rw [norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (ρ.cost_integral _ k) (norm_nonneg _)

#print axioms XuGap.SphereLaw.cost_integral
#print axioms XuGap.SphereLaw.smallTests_of_L1

end XuGap
