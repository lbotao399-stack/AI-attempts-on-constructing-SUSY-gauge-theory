import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace D06HuberBoundary150

/-- Completion of square for the unconstrained profile. -/
theorem quad_opt (B z h : ℝ) (hB : 0 < B) :
    h*z - B*h^2 ≤ z^2/(4*B) := by
  apply (le_div_iff₀ (by positivity : 0 < 4*B)).2
  nlinarith [sq_nonneg (2*B*h-z)]

/-- Exact linear optimum in the positive saturated branch. -/
theorem sat_opt (B z t h : ℝ) (hB : 0 < B) (hlim : h ≤ t)
    (hz : 2*B*t ≤ z) : h*z-B*h^2 ≤ t*z-B*t^2 := by
  have hh : 0 ≤ t-h := sub_nonneg.mpr hlim
  have hp : 0 ≤ (t-h)*(z-2*B*t) := mul_nonneg hh (sub_nonneg.mpr hz)
  have hq : 0 ≤ B*(t-h)^2 := mul_nonneg hB.le (sq_nonneg _)
  nlinarith only [hp,hq]

/-- The clipped quadratic and the excess absolute value are both paid
by the same true convex Huber branch, separately. -/
theorem clip_saturated (B z t : ℝ) (hB : 0 < B) (ht : 0 ≤ t)
    (hz : 2*B*t ≤ z) :
    (2*B*t)^2 ≤ 4*B*(t*z-B*t^2) ∧
    t*(z-2*B*t) ≤ t*z-B*t^2 := by
  have hp : 0 ≤ t*(z-2*B*t) := mul_nonneg ht (sub_nonneg.mpr hz)
  have hq : 0 ≤ 4*B*(t*(z-2*B*t)) :=
    mul_nonneg (by positivity) hp
  have hr : 0 ≤ B*t^2 := mul_nonneg hB.le (sq_nonneg _)
  constructor <;> nlinarith only [hq,hr]

theorem clip_unsaturated (B z : ℝ) (hB : 0 < B) :
    z^2 = 4*B*(z^2/(4*B)) := by field_simp

/-- If the directional optimum is constrained by u_max, it is legal
to use twice the linear entropy / u_max price. -/
theorem directional_saturation (B w u D : ℝ)
    (hu : 0 < u) (h : B*u^2*w^2 ≤ D) :
    D/u+B*u*w^2 ≤ 2*D/u := by
  apply (le_div_iff₀ hu).2
  have he : (D/u+B*u*w^2)*u = D+B*u^2*w^2 := by field_simp
  rw [he]
  linarith

theorem selected_small_exp : (1/3:ℚ)+1/3=2/3 := by norm_num
theorem avg_small_exp : (1/3:ℚ)+4/3=5/3 := by norm_num
theorem selected_large_exp : (1:ℚ)+2=3 := by norm_num
theorem avg_large_exp : (4/3:ℚ)+2=10/3 := by norm_num
theorem directional_exp : (1:ℚ)+1/6=7/6 := by norm_num

#print axioms quad_opt
#print axioms sat_opt
#print axioms clip_saturated
#print axioms clip_unsaturated
#print axioms directional_saturation
#print axioms selected_small_exp
#print axioms avg_small_exp
#print axioms selected_large_exp
#print axioms avg_large_exp
#print axioms directional_exp
end D06HuberBoundary150
