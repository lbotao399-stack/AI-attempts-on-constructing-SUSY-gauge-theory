import Recon.Compose.Tube
import Recon.Proof.ExpFactor
import Recon.Proof.ExpFamily
import Recon.Proof.Cutoff
import Recon.Proof.ConeDecay
import Recon.Proof.Transform
import Recon.Proof.Attach
import Recon.Proof.ProductFunction
import Recon.Proof.FamilyIntegral
import Recon.Proof.ShiftFamily
import Recon.Proof.Exchange
import Recon.Proof.CommonShift
import Recon.Proof.Damping
import Recon.Proof.ChainLimit
import Recon.Proof.Insertion

/-! # The leaf `TubeFunction` -/

namespace Recon

/-- **Leaf `TubeFunction`.** The vacuum expectation values are boundary values of a function that is holomorphic in the tube. Its averages at
Euclidean points are matrix elements of the smearing with one Schwartz function, which does not depend on the theory. -/
theorem tubeFunction : LatticeDag.Sectors.TubeFunction :=
  tubeFunction_of_nodes (tubeCore_of_nodes productFunction familyIntegral (exchange_of familyIntegral shiftFamily)
    (kernels_of_nodes (expFamily_of expFactor) cutoff coneDecay transform attach) commonShift
    (insertion_of productFunction attach shiftFamily) (chainLimit_of damping))

end Recon
