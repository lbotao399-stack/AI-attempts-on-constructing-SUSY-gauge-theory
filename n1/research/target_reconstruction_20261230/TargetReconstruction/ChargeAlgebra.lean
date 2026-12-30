import TargetReconstruction.ChargeAlgebra.Compose
import TargetReconstruction.ChargeAlgebra.MomentumTurn
import TargetReconstruction.ChargeAlgebra.Polarize
import TargetReconstruction.ChargeDomain

/-! # The algebra of the charges -/

namespace TargetReconstruction

/-- The momentum formula with the trace over the spinor index gives the full algebra of the charges on the domain. -/
theorem chargeAlgebra : ChargeAlgebra := chargeAlgebra_of chargeDomain polarize momentumTurn

end TargetReconstruction
