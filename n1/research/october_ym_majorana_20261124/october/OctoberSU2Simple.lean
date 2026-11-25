-- SPDX-License-Identifier: Apache-2.0
import SU2Ideal
import ConcreteSU2

set_option autoImplicit false
namespace OctoberRecovery

/-- The closed public simplicity proposition for the defining representation. -/
theorem su2_simple : YangMills.su2.IsSimple := SU2.defining_lie_simple

end OctoberRecovery

open Lean in
run_cmd do
  let env ← getEnv
  let some recovered := env.find? ``OctoberRecovery.su2_simple | throwError "Missing recovered theorem"
  let some original := env.find? ``YangMills.su2Simple | throwError "Missing submitted theorem"
  unless recovered.type == original.type do throwError "Different public types"
  let used := recovered.getUsedConstantsAsSet
  unless used.contains ``OctoberRecovery.SU2.defining_lie_simple do throwError "Missing ideal proof"
  for name in [``YangMills.su2Simple, ``YM.Examples.SU2.simple] do
    if used.contains name then throwError "Used submitted simplicity declaration: {name}"

#print axioms OctoberRecovery.su2_simple
