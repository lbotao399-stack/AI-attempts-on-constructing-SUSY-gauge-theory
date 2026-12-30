import Recon.Proof.OuterDecayHalf
import Recon.Proof.VacTotalFromCharge

/-! # The leaf `TotalFromCharge`, assembled -/

namespace Recon

/-- **The leaf `TotalFromCharge`.** At zero vacuum energy the total variation of each product of fields by the charge has vacuum value zero. -/
theorem totalFromCharge : LatticeDag.Action.TotalFromCharge := Vac.totalFromCharge chargeVacuum Vac.oddWord

end Recon
