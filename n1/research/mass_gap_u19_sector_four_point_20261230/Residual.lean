import SectorFourth.ColourSum
import SectorFourth.PairSum

/-! Exact normalized four point defect in the limiting free Majorana model. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped ComplexConjugate
variable {k : ℕ}

def freeValues : Fin 7 → ℂ := ![748/81,3,3,0,0,1/243,3]

theorem entries : (fun j => direct (samples j) axis) = freeValues := by
  funext j
  fin_cases j
  · exact four_sum
  · change direct (bilinear ![0,1]) axis = 3
    norm_num [pair_sum,plus0,plus1,val0,val1]
  · change direct (bilinear ![2,3]) axis = 3
    norm_num [pair_sum,plus2,plus3,val2,val3]
  · change direct (bilinear ![0,2]) axis = 0
    norm_num [pair_sum,plus0,plus2,val0,val2]
  · change direct (bilinear ![1,3]) axis = 0
    norm_num [pair_sum,plus1,plus3,val1,val3]
  · change direct (bilinear ![0,3]) axis = 1/243
    norm_num [pair_sum,plus0,plus3,val0,val3]
  · change direct (bilinear ![1,2]) axis = 3
    norm_num [pair_sum,plus1,plus2,val1,val2]

theorem excess : defect freeValues = 2/9 := by
  change (748 / 81 : ℂ) - (3 * 3 + 0 * 0 + 1 / 243 * 3) = 2 / 9
  norm_num

theorem obstruction : defect freeValues ≠ 0 := by rw [excess]; norm_num

#print axioms SectorFourth.freeValues
#print axioms SectorFourth.entries
#print axioms SectorFourth.excess
#print axioms SectorFourth.obstruction

end SectorFourth
end
