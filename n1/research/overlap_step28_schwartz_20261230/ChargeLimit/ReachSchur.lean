import ChargeLimit.ReachAction

/-! The Schur energy pairs one lifted pulse against one bare crossing coordinate. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LocalResponse

open Chart (Near Index Bounds)
variable {N : ℕ+} {c : SU2 → ℝ} {n d : ℕ} {x y z : Index N} {p q r : ℝ}
open Haar (Edge straight)
open Chart (seed unit encode)
open FreeHessian (I idx inverse)
variable {D M K : ℝ}
open Force (Face faces visits)
open FreeHessian (touched stars active member readL firstTerm localH probe Bound ray)
variable {i j k : I N} {f : Face N} {X Y Z : Chart.Field N}
variable {a b : Coarse N}
open Chart (hessian action)
variable (L : Bounds c)

include L in
lemma schur (a b : Coarse N) :
    hessian (action c 0) 0 (lift a) (lift b) =
      hessian (action c 0) 0 (lift a) (unit (cross N b)) := by
  rw [lift_eq L,lift_eq L]
  have he := L.orthogonal L.zero_le L.origin (unit (cross N a))
    (L.response_free L.zero_le L.origin (unit (cross N b)))
  rw [map_sub,sub_eq_zero] at he
  exact he

def scale (L : Bounds c) (q K : ℝ) := 6 * (L.B * (K/q))

theorem classical (g : Core q K) (hp : 0 ≤ p) (hp' : p < 1) (e : q = p^2)
    (a b : Coarse N) :
    |hessian (action c 0) 0 (lift a) (lift b)| ≤
      scale L q K * p ^ steps (cross N a) (cross N b) := by
  have hB := L.B_pos
  have hq := g.pos
  have hK := g.scale
  rw [schur L]
  refine (action_bound L g (g.pulse a) (cross N b)).trans ?_
  rw [scale,e]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _)
    (by nlinarith only [hp,hp'.le] : p^2 ≤ p) _) (by positivity)

end ChargeLimit.LocalResponse
