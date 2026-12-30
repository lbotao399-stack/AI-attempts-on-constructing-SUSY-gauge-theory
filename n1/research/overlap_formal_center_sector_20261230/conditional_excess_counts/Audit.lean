import Defect
import Comparison
import Variation

namespace ExcessAudit

theorem zeroActivation : CutDefect.cut 7 0 [0,1,4,9] 5 = 0 := by decide

theorem tiedFloor : CutDefect.cut 7 3 [0,1,3,7,9] 6 = 1701 := by decide

theorem signedPartial : CutDefect.cut 7 0 [0,0,0] 2 = -686 := by decide

theorem oppositeReadings :
    SignedSweep.surplus (⟨2,2,5,3⟩,⟨1,0,0,0⟩) = 1 := by decide

end ExcessAudit

#print axioms CutDefect.loss
#print axioms CutDefect.weight
#print axioms CutDefect.bill
#print axioms CutDefect.cut
#print axioms CutDefect.split
#print axioms CutDefect.allOrders
#print axioms CutDefect.budget
#print axioms CutDefect.err
#print axioms CutDefect.step
#print axioms CutDefect.hull
#print axioms CutDefect.truncation
#print axioms CutDefect.mix
#print axioms CutDefect.tilted
#print axioms Conditioned.total
#print axioms Conditioned.swap
#print axioms Conditioned.scale
#print axioms Conditioned.pairSum
#print axioms Conditioned.positive
#print axioms Conditioned.sub
#print axioms Conditioned.crossed
#print axioms Conditioned.mirrored
#print axioms Conditioned.rayleigh
#print axioms SignedSweep.Bin
#print axioms SignedSweep.Good
#print axioms SignedSweep.magnitude
#print axioms SignedSweep.absCost
#print axioms SignedSweep.pairCost
#print axioms SignedSweep.surplus
#print axioms SignedSweep.transported
#print axioms SignedSweep.difference
#print axioms SignedSweep.price
#print axioms SignedSweep.sweep
#print axioms SignedSweep.goodBin
#print axioms ExcessAudit.zeroActivation
#print axioms ExcessAudit.tiedFloor
#print axioms ExcessAudit.signedPartial
#print axioms ExcessAudit.oppositeReadings
