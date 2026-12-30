import Recon.Compose.Fibres
import Recon.Proof.CellLimit
import Recon.Proof.FieldRules
import Recon.Proof.MomentumBound
import Recon.Proof.StateCell
import Recon.Proof.StateField
import Recon.Proof.StateGroup
import Recon.Proof.WordOrbit
import Recon.Proof.WordTurn
import Recon.Proof.WordsDense

namespace Recon

/-- **The leaf `SectorFibres`.** -/
theorem sectorFibres : LatticeDag.Sectors.SectorFibres :=
  sectorFibres_of_nodes (Fib.statesExist_of Fib.cellLimit (Fib.cellState_of Fib.momentumBound)) stateGroup wordOrbit wordTurn stateField wordsDense fieldRules

end Recon
