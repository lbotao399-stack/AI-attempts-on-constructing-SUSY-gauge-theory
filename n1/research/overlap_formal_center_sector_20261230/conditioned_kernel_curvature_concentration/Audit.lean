import Sweep
import Clip
import Dyadic
import Gram
import Collar
namespace ConcentrationAudit
#print axioms ShellCount.growth
#print axioms ShellCount.budget
#print axioms ShellCount.half
#print axioms ShellCount.rate
#print axioms SliceCharge.manyFixed
#print axioms SliceCharge.leaf
#print axioms SliceCharge.treeCost
#print axioms SliceCharge.total
#print axioms SliceCharge.chargeSum
#print axioms SliceCharge.search
#print axioms SliceCharge.exponent
#print axioms SliceCharge.margin
#print axioms HardFloor.mulAll
#print axioms HardFloor.split
#print axioms HardFloor.clip
#print axioms HardFloor.clipSlots
#print axioms HardFloor.minor
#print axioms HardFloor.attained
#print axioms HardFloor.signCost
#print axioms HardFloor.retained
#print axioms FiveCuts.noise
#print axioms FiveCuts.iterate
#print axioms FiveCuts.indexBound
#print axioms FiveCuts.five
#print axioms FiveCuts.sums
#print axioms FiveCuts.shells
#print axioms ResponseCost.score
#print axioms ResponseCost.mass
#print axioms ResponseCost.split
#print axioms ResponseCost.headCost
#print axioms ResponseCost.tailCost
#print axioms ResponseCost.active
#print axioms ResponseCost.marked
#print axioms ResponseCost.weighted
#print axioms ResponseCost.markedCost
#print axioms ResponseCost.fourier
example : HardFloor.clip 2 [6,2,0,0] = 48 := by decide
example : ResponseCost.score 100 3 [(1,40),(2,1)] = 106 := by decide
example : FiveCuts.noise 2 1 1 5 = 31 := by decide
end ConcentrationAudit
