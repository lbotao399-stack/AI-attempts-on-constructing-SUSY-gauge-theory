import Border
import Moments
import Interpolation
import Cuts

namespace LinkChecks

#print axioms Border.Laws
#print axioms Border.Series
#print axioms Border.conv
#print axioms Border.Starts
#print axioms Border.convolution
#print axioms Border.Entry
#print axioms Border.terms
#print axioms Border.order
#print axioms Border.initial
#print axioms Border.product
#print axioms Border.wrongColumn
#print axioms Border.Word
#print axioms Border.readAt
#print axioms Border.diagonal
#print axioms Border.leading
#print axioms LinkMoments.total
#print axioms LinkMoments.add
#print axioms LinkMoments.scale
#print axioms LinkMoments.mean
#print axioms LinkMoments.covar
#print axioms LinkMoments.twice
#print axioms LinkMoments.linear
#print axioms LinkMoments.mixed
#print axioms LinkMoments.monotone
#print axioms LinkMoments.pairBound
#print axioms LinkMoments.Mode
#print axioms LinkMoments.correction
#print axioms LinkMoments.cost
#print axioms LinkMoments.modes
#print axioms LinkMoments.isolate
#print axioms Reading.evalAt
#print axioms Reading.difference
#print axioms Reading.smaller
#print axioms Reading.remainder
#print axioms Reading.recover
#print axioms Reading.interpolate
#print axioms CutParity.Observation
#print axioms CutParity.contrast
#print axioms CutParity.misses
#print axioms CutParity.ignored
#print axioms CutParity.linear
#print axioms CutParity.patches
#print axioms CutParity.cancellation
#print axioms CutParity.twoCuts

example : Reading.recover [3,6,15,30] (Reading.evalAt [7,-5,3,1]) = 7 := by decide

example : LinkMoments.correction ⟨1,4,3,0⟩ = 12 := by decide

example : Border.readAt 2 [((1 : Int), [⟨fun i => if i = 1 then 3 else 0,
      1, by intro i hi; simp [show i ≠ 1 by omega]⟩,
      ⟨fun i => if i = 1 then 4 else 0,
      1, by intro i hi; simp [show i ≠ 1 by omega]⟩])] = 12 := by decide

end LinkChecks
