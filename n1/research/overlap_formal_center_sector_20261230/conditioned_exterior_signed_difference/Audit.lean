import Trace
import Moments
import Path
import Translate

namespace LinkChecks

#print axioms BallTrace.sumTo
#print axioms BallTrace.segment
#print axioms BallTrace.sumShells
#print axioms BallTrace.threeSteps
#print axioms SignedMoments.total
#print axioms SignedMoments.plus
#print axioms SignedMoments.times
#print axioms SignedMoments.right
#print axioms SignedMoments.diff
#print axioms SignedMoments.two
#print axioms SignedMoments.separable
#print axioms SignedMoments.minus
#print axioms SignedMoments.det
#print axioms SignedMoments.factor
#print axioms SignedMoments.centered
#print axioms SignedMoments.tilt
#print axioms SignedMoments.mixture
#print axioms SignedMoments.powerCenter
#print axioms PathTest.moment
#print axioms PathTest.expansion
#print axioms PathTest.trunc
#print axioms PathTest.step
#print axioms PathTest.low
#print axioms PathTest.cancel
#print axioms PathTest.truncatePositive
#print axioms PathTest.powers
#print axioms PathTest.leakage
#print axioms PathTest.commonPart
#print axioms PathTest.excess
#print axioms Translate.hit
#print axioms Translate.bonferroni
#print axioms Translate.summed
#print axioms Translate.thin
#print axioms Translate.charge
#print axioms Translate.excess

example : BallTrace.sumTo (fun i => 64 / (4^i)) 4 = 85 := by decide
example : SignedMoments.det [1,2,3] (fun _ => 1) (fun _ => 1)
    (fun i => i) (fun i => i) = 6 := by decide
example : PathTest.trunc 1 2 (PathTest.low (fun _ => 1) 2) 6 = 13 := by decide

end LinkChecks
