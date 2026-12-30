import Recon.Proof.BoostNormal
import Recon.Proof.ParamFamily
import Recon.Proof.ReverseOrder
import Recon.Proof.StripFacts
import Recon.Proof.StripTurned
import Recon.Proof.StripWord
import Recon.Proof.WedgeKernels
import Recon.Proof.WedgeTotal

namespace Recon

open Fixed

theorem Fixed.stripWord : StripWord := stripWord_of (wedgeKernels_of paramFamily)

/-- **The leaf `LorentzFixed`.** -/
theorem lorentzFixed : LatticeDag.Sectors.LorentzFixed :=
  lorentzFixed_of_nodes stripFacts (stripTurned_of stripWord stripFacts) reverseOrder (wedgeTotal_of stripWord stripFacts) boostNormal

end Recon
