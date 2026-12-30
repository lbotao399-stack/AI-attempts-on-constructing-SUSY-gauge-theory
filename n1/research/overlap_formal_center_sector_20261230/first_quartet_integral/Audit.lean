import Orbit

namespace QuartetChecks
open QuartetMax QuartetOrbit

def sample : List Row := [(0,1),(0,3),(6,6),(0,0),(4,4)]

theorem rounded : certify sample = [(0,2),(0,3),(6,6),(0,2),(4,4)] := by decide

theorem samplePass : Trial sample := by
  simp only [Trial,sample,crossing,bank]
  decide

theorem sampleReject : ¬ Trial [(0,3),(0,0),(6,0)] := by
  simp only [Trial,crossing,bank]
  decide

theorem sampleBound : load sample ≤ 4*fuel sample := pay _ samplePass

end QuartetChecks

#print axioms QuartetMax.Row
#print axioms QuartetMax.values
#print axioms QuartetMax.Cross
#print axioms QuartetMax.Correct
#print axioms QuartetMax.bank
#print axioms QuartetMax.prefixBound
#print axioms QuartetMax.reach
#print axioms QuartetMax.crossing
#print axioms QuartetMax.total
#print axioms QuartetMax.bill
#print axioms QuartetMax.cash
#print axioms QuartetMax.threshold
#print axioms QuartetMax.layers
#print axioms QuartetMax.advance
#print axioms QuartetMax.layerCost
#print axioms QuartetMax.layerId
#print axioms QuartetMax.young
#print axioms QuartetMax.accounting
#print axioms QuartetMax.element
#print axioms QuartetMax.maximal
#print axioms QuartetOrbit.best
#print axioms QuartetOrbit.level
#print axioms QuartetOrbit.certify
#print axioms QuartetOrbit.same
#print axioms QuartetOrbit.crossEq
#print axioms QuartetOrbit.makesCorrect
#print axioms QuartetOrbit.Trial
#print axioms QuartetOrbit.load
#print axioms QuartetOrbit.fuel
#print axioms QuartetOrbit.unchanged
#print axioms QuartetOrbit.dominated
#print axioms QuartetOrbit.pay
#print axioms QuartetOrbit.allMarks
#print axioms QuartetOrbit.strata
#print axioms QuartetOrbit.selector
#print axioms QuartetChecks.sample
#print axioms QuartetChecks.rounded
#print axioms QuartetChecks.samplePass
#print axioms QuartetChecks.sampleReject
#print axioms QuartetChecks.sampleBound
