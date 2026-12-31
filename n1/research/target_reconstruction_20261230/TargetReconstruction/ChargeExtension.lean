import TargetReconstruction.ChargeExtension.Core
import TargetReconstruction.ChargeExtension.Bound
import TargetReconstruction.ChargeExtension.Extend
import TargetReconstruction.ChargeExtension.Compose

/-! # Charges on all smooth vectors (`ChargeExtension`) -/

namespace TargetReconstruction

/-- Charges that are given on words extend to all smooth vectors, with their adjoint, their algebra, their covariance and the variations of all fields. -/
theorem chargeExtension : ChargeExtension :=
  Extension.composeNode Extension.coreNode Extension.boundNode Extension.extendNode

end TargetReconstruction
