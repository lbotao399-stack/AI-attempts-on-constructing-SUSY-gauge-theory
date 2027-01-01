import ChargeLimit.StationPullback

/-! The nonlinear stationary Hessian, constrained quadratic operator and joint integrated vacuum coefficient have the same normalization. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Bounds
variable (L : Bounds c) {X Y Z : Field N}

lemma center (N : ℕ+) : ‖(0:Tree.Links N)‖ < L.margin := by simpa using L.margin_pos

theorem classical_hessian (A : Tree.Links N) :
    diag (L.reduced 0) 0 A = Tree.effective A / 2 := by
  rw [diag,L.reduced_schur L.zero_le (L.center _),L.lift_zero L.zero_le]
  change diag (action c 0) 0 (fderiv ℝ (L.lift 0) 0 A) = _
  rw [flat L.valid,L.tangent_energy]

lemma compare (A : Tree.Links N) :
    Tree.kinetic A / 4 ≤ Tree.effective A ∧ Tree.effective A ≤ Tree.kinetic A := by
  rw [Tree.effective,Tree.kinetic,Finset.sum_div]
  exact ⟨Finset.sum_le_sum fun a _ => (Whitney.bounds (A a)).1,
    Finset.sum_le_sum fun a _ => (Whitney.bounds (A a)).2⟩

theorem classical_bounds (A : Tree.Links N) :
    Tree.kinetic A / 8 ≤ diag (L.reduced 0) 0 A ∧
    diag (L.reduced 0) 0 A ≤ Tree.kinetic A / 2 := by
  rw [L.classical_hessian]
  constructor <;> linarith [(compare A).1,(compare A).2]

theorem integrated {P : ℝ → GaugeField N} {A : Tree.Links N}
    (hp : Thermal.Model.Smooth P) (k : Tree.Tangent P A) :
    Tendsto (fun p : ℝ × ℝ => Thermal.Vacuum.cost p.1 c (P p.2) / p.2^2)
      Thermal.punctured (𝓝 (diag (L.reduced 0) 0 A / 2)) := by
  rw [L.classical_hessian,show Tree.effective A / 2 / 2 = Tree.effective A / 4 by ring]
  exact Thermal.Vacuum.joint L.valid hp k

end Bounds

end ChargeLimit.Chart
