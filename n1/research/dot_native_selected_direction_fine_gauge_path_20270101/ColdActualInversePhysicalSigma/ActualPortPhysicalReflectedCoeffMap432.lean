import ActualPortOriginalPhysicalSigmaInverse432
/-! Actual reflected physical local polynomial expressed in the
generalized local linear/quadratic coefficient roster. The physical
partner site and signed plaquette coefficients are literal; no
unregistered ambient coefficient or local contact is supplied. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1600000
variable {B m:Side}
variable [LinearOrder (Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]

theorem actualPortOriginalToPhysicalSigmaSum432 {N:Side}{ι:Type*}[Fintype ι](F:ι→actualPortGrass432 (Single N)):
    actualPortOriginalToPhysicalSigma432 N (∑i,F i)=∑i,actualPortOriginalToPhysicalSigma432 N (F i):=by
  simp only [actualPortOriginalToPhysicalSigma432,map_sum]
theorem actualPortOriginalToPhysicalSigmaSmul432 {N:Side}(z:ℂ)(O:actualPortGrass432 (Single N)):
    actualPortOriginalToPhysicalSigma432 N (z•O)=z•actualPortOriginalToPhysicalSigma432 N O:=by
  simp only [actualPortOriginalToPhysicalSigma432,map_smul]
theorem actualPortOriginalToPhysicalSigmaMul432 {N:Side}(O Q:actualPortGrass432 (Single N)):
    actualPortOriginalToPhysicalSigma432 N (O*Q)=actualPortOriginalToPhysicalSigma432 N O*actualPortOriginalToPhysicalSigma432 N Q:=by
  simp only [actualPortOriginalToPhysicalSigma432,map_mul]

end
end Paper
#print axioms Paper.actualPortOriginalToPhysicalSigmaSum432
#print axioms Paper.actualPortOriginalToPhysicalSigmaSmul432
#print axioms Paper.actualPortOriginalToPhysicalSigmaMul432
