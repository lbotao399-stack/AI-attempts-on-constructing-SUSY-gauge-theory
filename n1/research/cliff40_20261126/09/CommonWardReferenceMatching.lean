import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
open scoped BigOperators
namespace Cliff40CommonWardReferenceMatching

-- In the even coefficient algebra, move precisely the common reference
-- outside the actual finite forest/coat sum, retaining each difference.
theorem common_forest_factor {R ι : Type*} [CommRing R] (s : Finset ι)
    (c : R) (w d x : ι → R) :
    (∑ i ∈ s, w i * (c * d i) * x i) = c * (∑ i ∈ s, w i * d i * x i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

-- Cross contacts agree only after the physical skew/odd signs are kept.
theorem mixed_split {R : Type*} [CommRing R] (oo bb ob bo : R) (h : bo = ob) :
    oo + bb + ob + bo = bb + (oo + 2*ob) := by rw [h]; ring

-- An already extracted pure-mean factor must NOT be counted twice.
theorem reference_replace {R : Type*} [CommRing R] (pf pure dressed mixed : R) :
    pf * (pure * dressed) * mixed = (pf * pure * dressed) * mixed := by ring

#print axioms common_forest_factor
#print axioms mixed_split
#print axioms reference_replace
end Cliff40CommonWardReferenceMatching
