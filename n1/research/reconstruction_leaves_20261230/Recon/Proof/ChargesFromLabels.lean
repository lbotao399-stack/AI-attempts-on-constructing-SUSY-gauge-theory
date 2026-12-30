import Recon.Compose.Charges
import Recon.Proof.VaryBound
import Recon.Proof.VaryExtend

open Recon.Charge in
/-- **The leaf.** The supercharges exist, from the variations of the labels alone. -/
theorem Recon.chargesFromLabels : LatticeDag.Action.ChargesFromLabels :=
  chargesFromLabels_of (varyAdjoint_of starLaws) varyBound extendVary varyRule adjointAll

#print axioms Recon.chargesFromLabels
