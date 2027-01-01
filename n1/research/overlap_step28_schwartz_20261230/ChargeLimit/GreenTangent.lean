import ChargeLimit.GreenLeast
import ChargeLimit.GreenFiber

/-! The derivative of the true stationary classical section equals the independently defined Schur optimizer, for every velocity. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Bounds
variable (L : Bounds c) {X Y Z : Field N}

theorem identify (A : Tree.Links N) :
    L.response L.zero_le L.origin (seed N A) = encode (Forest.optimum N A) := by
  have hr : Fiber A (L.response L.zero_le L.origin (seed N A)) :=
    L.response_free L.zero_le L.origin _
  have he := L.variational L.zero_le L.origin (optimum_mem A)
  rw [flat L.valid,flat L.valid,links_encode,Forest.optimum_energy] at he
  have hd := nonneg (encode (Forest.optimum N A) - L.response L.zero_le L.origin (seed N A))
  have hf := Forest.tight hr.slice hr.down (by linarith)
  exact congrArg (encode (N:=N)) hf

lemma lift_zero (hs : |s| ≤ L.radius) (N : ℕ+) : L.lift s (0:Tree.Links N) = 0 := by
  rw [lift,actual,map_zero,L.solve_zero hs,add_zero]

theorem tangent (A : Tree.Links N) :
    fderiv ℝ (L.lift 0) 0 A = encode (Forest.optimum N A) := by
  have h0 : ‖(0:Tree.Links N)‖ < L.margin := by simpa using L.margin_pos
  rw [(L.lift_derivative L.zero_le h0).fderiv,ContinuousLinearMap.comp_apply]
  have he : L.lift 0 (0:Tree.Links N) = 0 := L.lift_zero L.zero_le N
  have h (X : Field N) (hx : ‖X‖ ≤ L.radius) (e : X = 0) :
      L.response L.zero_le hx (seed N A) = encode (Forest.optimum N A) := by
    subst X
    exact L.identify A
  exact h _ _ he

theorem tangent_energy (A : Tree.Links N) :
    Tree.kinetic (links (fderiv ℝ (L.lift 0) 0 A)) = Tree.effective A := by
  rw [L.tangent,links_encode,Forest.optimum_energy]

end Bounds

end ChargeLimit.Chart
