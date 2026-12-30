import SectorFourth.Weights
import SectorFourth.IndexSum

/-! Three colours give nine direct and nine crossed assignments with a common set of size three. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped ComplexConjugate
variable {k : ℕ}

theorem weight_sum : (∑ a, ∑ b, ∑ c, ∑ d, weights a b c d) = 748 / 81 := by
  simp [weights,Finset.sum_add_distrib,ite_and,Finset.sum_ite_irrel,Colour]
  norm_num

theorem four_sum : direct (bilinear ![0,1,2,3]) axis = 748 / 81 := by
  rw [direct_axis,colour_four]
  simp_rw [quartet_weight]
  exact weight_sum

#print axioms SectorFourth.weight_sum
#print axioms SectorFourth.four_sum

end SectorFourth
end
