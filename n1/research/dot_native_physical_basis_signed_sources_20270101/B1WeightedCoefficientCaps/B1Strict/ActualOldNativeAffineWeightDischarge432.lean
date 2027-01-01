import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
/-! Actual affine coefficient weight removal, applies to the exact original
A.L read without importing predictor/Gram/geometry bodies. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section
variable {G R X:Type}[Fintype G][Fintype R][PseudoMetricSpace X]
theorem actualOldNativeAffineWeightDischarge432(L:R→G→ℝ)(anchorR:R→X)(anchorG:G→X)
    (ρ B:ℝ)(hρ:0≤ρ)
    (hR:∀i:R,∑q:G,|L i q| *Real.exp (ρ*dist (anchorR i) (anchorG q))≤B)
    (hC:∀q:G,∑i:R,|L i q| *Real.exp (ρ*dist (anchorR i) (anchorG q))≤B):
    (∀i:R,∑q:G,|L i q|≤B)∧(∀q:G,∑i:R,|L i q|≤B):=by
  have hmono(i:R)(q:G):|L i q|≤|L i q| *Real.exp (ρ*dist (anchorR i) (anchorG q)):=
    le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg hρ dist_nonneg))
  exact ⟨fun i=>(Finset.sum_le_sum (fun q _=>hmono i q)).trans (hR i),
    fun q=>(Finset.sum_le_sum (fun i _=>hmono i q)).trans (hC q)⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineWeightDischarge432
