import Shell.Charge
import Shell.Leaf
import TorusSum.Total
import SchwartzKernel.Pair

/-! # The node `AuxiliaryTransfer`

Its four inputs in `LatticeDag` are proved: `ConstantPair`, `TorusSum`, and here `LocalWard` and `ShellLimit`. -/

namespace Shell

/-- **The node `AuxiliaryTransfer` (U17), without hypotheses.** -/
theorem auxiliaryTransfer : LatticeGap.Xi.AuxiliaryTransfer :=
  LatticeDag.Xi.auxiliaryTransfer_of_leaves SchwartzKernel.constantPair localWard TorusSum.torusSum shellLimit

end Shell
