import TargetOverlapRow.Letter

/-! Recover the literal Grassmann derivative and the link tangent on the original doubled grid. -/

namespace TargetOverlapRow
open YM.CF Paper Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}

theorem single_derivative (l i : Component N) :
    Paper.deriv l (gluino i) = if l = i then 1 else 0 := by
  have h := deriv_gen l i (1 : Grassmann N)
  rw [one_mul, Paper.deriv_one, zero_mul, sub_zero] at h
  exact h

theorem differentiating (y : Paper.Lattice N) (ρ σ t : Fin 4)
    (U : GaugeField (N * 2)) (l : Component N) :
    Paper.deriv l (latticeField y U (.strength ρ σ t)) =
      letter y ρ σ t U l • (1 : Grassmann N) := by
  rw [← actual]
  simp [map_sum, single_derivative, smul_ite]

theorem twice (y : Paper.Lattice N) (ρ σ t : Fin 4)
    (U : GaugeField (N * 2)) (l k : Component N) :
    Paper.deriv l (Paper.deriv k (latticeField y U (.strength ρ σ t))) = 0 := by
  rw [differentiating, map_smul, Paper.deriv_one, smul_zero]

theorem fine_direction (x : Paper.Lattice N) (μ : Fin 4) (a : Fin 3)
    (U : GaugeField (N * 2)) {c : SU2 → ℝ} (β : ℝ) (hc : IsCutoff c)
    (h : wilsonWeight β c U ≠ 0) :
    HasDerivAt (fun t : ℝ => overlap (opposite N)
      (fermionLinks (turnLink (fineSite x, μ) a t U)))
      (overlapSlope (opposite N) (fermionLinks U) (x, μ) a) 0 := by
  simp_rw [links_turn]
  apply overlap_deriv
  let w := wilsonFamily N β hc
  have cont : ContinuousAt (fun t => w.density (turnLink (fineSite x, μ) a t U)) 0 :=
    (w.continuous.comp (turnLink_path _ _ _)).continuousAt
  have nn := cont.eventually_ne (y := 0) (by rw [turnLink_zero]; exact h)
  refine nn.mono fun t ht => ?_
  rw [← links_turn]
  exact w.regular _ ht

end
end TargetOverlapRow

#print axioms TargetOverlapRow.single_derivative
#print axioms TargetOverlapRow.differentiating
#print axioms TargetOverlapRow.twice
#print axioms TargetOverlapRow.fine_direction
