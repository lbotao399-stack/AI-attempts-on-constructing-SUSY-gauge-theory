import QlApprox

/-!
# Annihilators of the local graph also annihilate the whole smooth graph
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner
namespace ChargeLift
variable {T : Theory}

variable {A C : Module.End ℂ T.U.smooth}

theorem annihilate (s : Seed T) (r : Row T A) (e : Dual T A C) (u w : T.H)
    (h : ∀ v ∈ T.localVectors, ⟪u,(v : T.H)⟫_ℂ + ⟪w,(A v : T.H)⟫_ℂ = 0)
    (v : T.U.smooth) : ⟪u,(v : T.H)⟫_ℂ + ⟪w,(A v : T.H)⟫_ℂ = 0 := by
  have b : WeakPair T A (w,-u) := by
    intro z m
    have g : ⟪-u,(z : T.H)⟫_ℂ = ⟪w,(A z : T.H)⟫_ℂ := by
      rw [inner_neg_left]
      exact neg_eq_iff_add_eq_zero.mpr (h z m)
    simpa only [inner_conj_symm] using congrArg conj g
  have y := pair_mem s r e b
  rw [graph_eq s r e] at y
  have z := (adj_graph _ (op_dense s A) _).mp y _ (op_mem A v)
  change ⟪-u,(v : T.H)⟫_ℂ = ⟪w,(A v : T.H)⟫_ℂ at z
  rw [inner_neg_left] at z
  exact neg_eq_iff_add_eq_zero.mp z

#print axioms ChargeLift.annihilate
end ChargeLift
