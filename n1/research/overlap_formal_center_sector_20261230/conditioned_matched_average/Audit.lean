import Tilt
import Prediction
import Bound

namespace LinkChecks

#print axioms MatchedTilt.avg
#print axioms MatchedTilt.mass
#print axioms MatchedTilt.add
#print axioms MatchedTilt.sub
#print axioms MatchedTilt.scale
#print axioms MatchedTilt.scaleRight
#print axioms MatchedTilt.constant
#print axioms MatchedTilt.pair
#print axioms MatchedTilt.swap
#print axioms MatchedTilt.pairSub
#print axioms MatchedTilt.exchange
#print axioms MatchedTilt.covariance
#print axioms MatchedTilt.replicate
#print axioms MatchedTilt.slope
#print axioms MatchedTilt.positive
#print axioms MatchedTilt.sqNonneg
#print axioms MatchedTilt.lower
#print axioms MatchedSupport.kernel
#print axioms MatchedSupport.level
#print axioms MatchedSupport.cut
#print axioms MatchedSupport.levelZero
#print axioms MatchedSupport.levelHigh
#print axioms MatchedSupport.advance
#print axioms MatchedSupport.product
#print axioms MatchedSupport.full
#print axioms MatchedSupport.one
#print axioms MatchedSupport.two
#print axioms MatchedSupport.letters
#print axioms MatchedSupport.matchAll
#print axioms MatchedSupport.firstTwo
#print axioms MatchedSupport.rounded
#print axioms MatchedSupport.posterior
#print axioms MatchEstimate.mag
#print axioms MatchEstimate.magNonneg
#print axioms MatchEstimate.interval
#print axioms MatchEstimate.productMag
#print axioms MatchEstimate.projected
#print axioms MatchEstimate.stable

example : MatchedSupport.cut [3,-1,3] 2 = 9 := by decide
example : MatchedSupport.cut [3,-1,3] 3 = 0 := by decide
example : MatchedTilt.covariance [0,1,2] (fun _ => 1) (fun i => i) (fun i => i) = 6 := by decide

end LinkChecks
