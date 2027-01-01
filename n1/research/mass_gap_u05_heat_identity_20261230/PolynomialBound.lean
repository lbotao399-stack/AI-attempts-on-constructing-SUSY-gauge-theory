import ThermalWords.MatrixWords
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A Lipschitz constant on the radius-three ball. It may depend on every coefficient and the full lattice dimension. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap LatticeDag.Ordered LatticeDag.Exchange
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ}

theorem bound_C1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [ProperSpace E] {f : E → ℂ} (d : ContDiff ℂ 1 f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ S : E, ‖S‖ ≤ 3 → ‖f S‖ ≤ B ∧
    ∀ T : E, ‖T‖ ≤ 3 → ‖f S - f T‖ ≤ B * ‖S-T‖ := by
  let A := Metric.closedBall (0:E) 3
  have c : IsCompact A := isCompact_closedBall _ _
  have v : Convex ℝ A := convex_closedBall _ _
  obtain ⟨b,hb⟩ := c.exists_bound_of_continuousOn d.continuous.continuousOn
  obtain ⟨k,hk⟩ := c.exists_bound_of_continuousOn (d.continuous_fderiv le_rfl).continuousOn
  refine ⟨max (max b k) 0,le_max_right _ _,?_⟩
  intro S hS
  have s : S ∈ A := by simpa [A,Metric.mem_closedBall] using hS
  refine ⟨(hb S s).trans ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro T hT
  have t : T ∈ A := by simpa [A,Metric.mem_closedBall] using hT
  exact v.norm_image_sub_le_of_norm_fderiv_le (fun x _ => d.differentiable le_rfl x)
    (fun x hx => (hk x hx).trans ((le_max_right _ _).trans (le_max_left _ _))) t s

theorem source_bound (w : Obs n) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ S : Op n, ‖S‖ ≤ 3 → ‖berezinOf (charge*S) w‖ ≤ B ∧
    ∀ T : Op n, ‖T‖ ≤ 3 →
      ‖berezinOf (charge*S) w - berezinOf (charge*T) w‖ ≤ B * ‖S-T‖ :=
  bound_C1 (berezin_smooth w)

#print axioms ThermalWords.bound_C1
#print axioms ThermalWords.source_bound

end ThermalWords
end
