-- SPDX-License-Identifier: Apache-2.0
import OctoberWilsonLatticeBridge
import Lean

open Lean Elab Command Meta in
run_cmd liftTermElabM do
  let pairs := [
    (``OctoberRecovery.finite_wilson_energy, ``YangMills.energy_eq),
    (``OctoberRecovery.finite_wilson_law, ``YangMills.law_eq),
    (``OctoberRecovery.finite_wilson_moment, ``YangMills.moment_eq),
    (``OctoberRecovery.finite_wilson_smear, ``YangMills.smear_eq),
    (``OctoberRecovery.ordered_wilson_limit, ``YangMills.fromWilson),
    (``OctoberRecovery.projected_wilson_limit, ``YangMills.wilsonLimit)]
  for (proof,original) in pairs do
    let a ← getConstInfo proof
    let b ← getConstInfo original
    unless a.levelParams.length == b.levelParams.length do throwError "Different universe arity at {proof}"
    let expected := b.type.instantiateLevelParams b.levelParams (a.levelParams.map Level.param)
    unless ← isDefEq a.type expected do throwError "{proof} differs from {original}"
    logInfo m!"OCTOBER_LATTICE_BRIDGE {proof} {original}"
