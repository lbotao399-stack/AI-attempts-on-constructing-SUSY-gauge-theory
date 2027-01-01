import TargetOverlapRow.Strength

/-! A single actual strength letter as one three-color row on the gauge lattice. -/

namespace TargetOverlapRow
open YM.CF Paper Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}

def letter (y : Paper.Lattice N) (ρ σ t : Fin 4)
    (U : GaugeField (N * 2)) (l : Component N) : ℂ :=
  if l.1 = y ∧ l.2.1 = t then fieldStrength U y ρ σ l.2.2 else 0

theorem collapse {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (y : Paper.Lattice N) (ρ σ t : Fin 4)
    (U : GaugeField (N * 2)) (g : Component N → M) :
    (∑ l, letter y ρ σ t U l • g l) =
      ∑ b, fieldStrength U y ρ σ b • g (y,t,b) := by
  simp [Component, Fintype.sum_prod_type, letter, ite_smul, Finset.sum_ite_irrel,
    ite_and]

theorem actual (y : Paper.Lattice N) (ρ σ t : Fin 4)
    (U : GaugeField (N * 2)) :
    (∑ l, letter y ρ σ t U l • gluino l) = latticeField y U (.strength ρ σ t) :=
  collapse y ρ σ t U gluino

theorem continuous_letter (y : Paper.Lattice N) (ρ σ t : Fin 4)
    (l : Component N) : Continuous (fun U => letter y ρ σ t U l) := by
  unfold letter
  split
  · exact strength_continuous ..
  exact continuous_const

theorem letter_cost (y : Paper.Lattice N) (ρ σ t : Fin 4) (U : GaugeField (N * 2)) :
    ∑ l, ‖letter y ρ σ t U l‖ ^ 2 ≤ 3 := by
  calc
    _ = ∑ b, ‖fieldStrength U y ρ σ b‖ ^ 2 := by
      simp [Component, Fintype.sum_prod_type, letter, Finset.sum_ite_irrel,
        apply_ite norm, ite_pow, ite_and]
    _ ≤ ∑ _b : Fin 3, (1:ℝ)^2 := Finset.sum_le_sum fun b _ =>
      pow_le_pow_left₀ (norm_nonneg _) (strength_bound U y ρ σ b) 2
    _ = _ := by simp

end
end TargetOverlapRow

#print axioms TargetOverlapRow.letter
#print axioms TargetOverlapRow.collapse
#print axioms TargetOverlapRow.actual
#print axioms TargetOverlapRow.continuous_letter
#print axioms TargetOverlapRow.letter_cost
