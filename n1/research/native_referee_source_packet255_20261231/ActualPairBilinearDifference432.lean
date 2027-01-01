import Mathlib.Tactic
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
noncomputable section
namespace ActualOriginalPair
variable {V W Z : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]
theorem actualPairBilinearDifference (B : V →ₗ[ℂ] W →ₗ[ℂ] Z)
    (a a' : V) (b b' : W) :
    B a' b' - B a b = B (a' - a) b' + B a (b' - b) := by
  rw [map_sub,LinearMap.sub_apply,map_sub]
  abel
end ActualOriginalPair
end

#print axioms ActualOriginalPair.actualPairBilinearDifference
