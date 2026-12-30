import Boundary
import Prefix
import Placement
import Threshold

namespace ProtectedTests
open ChiralPrefix IndexPlacement MaskCharge

theorem exampleBill : bill [(-5,1),(0,4),(2,3)] [3,2,-6] = 38 := by decide

theorem meshPay :
    ∀ w, bill w [3,2,-6] ≤ bill w [5,1,-4] := by
  apply convexCost
  · decide
  · refine ⟨by decide, ?_⟩
    intro k h
    simp only [List.length_cons,List.length_nil] at h
    have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hc with rfl|rfl|rfl|rfl <;> decide

theorem signGain : power 1 1 0 0 1 = -2904 := by decide

theorem admissible : power 0 0 0 10 1 < 0 := by decide

theorem tooLarge : power 0 0 0 11 1 > 0 := by decide

end ProtectedTests

#print axioms ChiralPrefix.above
#print axioms ChiralPrefix.cost
#print axioms ChiralPrefix.partialSum
#print axioms ChiralPrefix.major
#print axioms ChiralPrefix.noCost
#print axioms ChiralPrefix.nonneg
#print axioms ChiralPrefix.anyPrefix
#print axioms ChiralPrefix.activePrefix
#print axioms ChiralPrefix.compare
#print axioms ChiralPrefix.bill
#print axioms ChiralPrefix.convexCost
#print axioms IndexPlacement.tot
#print axioms IndexPlacement.mono
#print axioms IndexPlacement.split
#print axioms IndexPlacement.scale
#print axioms IndexPlacement.swap
#print axioms IndexPlacement.unionBound
#print axioms IndexPlacement.siteBound
#print axioms IndexPlacement.power
#print axioms IndexPlacement.casesAtFit
#print axioms IndexPlacement.uniformDecay
#print axioms MaskCharge.Swap
#print axioms MaskCharge.jump
#print axioms MaskCharge.additive
#print axioms MaskCharge.nonzero
#print axioms MaskCharge.Count
#print axioms MaskCharge.incidence
#print axioms MaskCharge.action
#print axioms MaskCharge.coarseSupport
#print axioms MaskCharge.smallSupport
#print axioms MaskCharge.finiteObstruction
#print axioms ProtectedTests.exampleBill
#print axioms ProtectedTests.meshPay
#print axioms ProtectedTests.signGain
#print axioms ProtectedTests.admissible
#print axioms ProtectedTests.tooLarge

#print axioms ChargeBoundary.Face
#print axioms ChargeBoundary.exposed
#print axioms ChargeBoundary.leftValue
#print axioms ChargeBoundary.rightValue
#print axioms ChargeBoundary.outward
#print axioms ChargeBoundary.cancel
#print axioms ChargeBoundary.squares
#print axioms ChargeBoundary.young
#print axioms ChargeBoundary.row
#print axioms ChargeBoundary.cauchy
#print axioms ChargeBoundary.bound
