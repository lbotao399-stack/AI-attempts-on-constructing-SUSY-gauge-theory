-- SPDX-License-Identifier: Apache-2.0
import FundedSharpGram
import SharpGramRootsAudit

namespace OctoberRecovery.Sharp.Audit
open Lean Elab Command Meta

set_option maxHeartbeats 8000000 in
run_cmd liftTermElabM do
  let env ← getEnv
  let direct := [
    (``OctoberRecovery.Sharp.funded_table,
      [``YM.FullVolume.Final.from_spec, ``YM.PhysicalNext.Repeat.Legato.R2I.Funded.jewel,
       ``YM.PhysicalNext.Repeat.Legato.R2I.Funded.coverage,
       ``YM.PhysicalNext.Repeat.Legato.R2I.Funded.logPackage, ``OctoberRecovery.Sharp.for_table]),
    (``OctoberRecovery.Sharp.public_parity_gram,
      [``YM.Independent.fundedRun, ``OctoberRecovery.source_run_selection,
       ``OctoberRecovery.analytic_at_order, ``OctoberRecovery.Sharp.funded_table,
       ``OctoberRecovery.public_of_final, ``OctoberRecovery.parity_board_on,
       ``OctoberRecovery.Sharp.funded_margins])]
  for (theoremName, needed) in direct do
    let info ← getConstInfo theoremName
    let uses := info.getUsedConstantsAsSet
    for n in needed do
      unless uses.contains n do throwError "{theoremName} lacks direct supplier {n}"
    let axioms ← collectAxioms theoremName
    unless axioms.all ([`propext, `Classical.choice, `Quot.sound] : List Name).contains do
      throwError "Unexpected axiom at {theoremName}: {axioms}"
    logInfo m!"{theoremName}: {needed.length} direct suppliers, axioms {axioms}"
  let forbidden := [``YM.SharpGram.habitat, ``OctoberRecovery.Sharp.habitat,
    ``YM.SharpGram.common, ``YM.SharpGram.coordination, ``YM.Pert.Position.normalized_four,
    ``YM.Pert.Parity.parityEndpoint, ``OctoberRecovery.funded_position_parity]
  let .ok modules := relevantModules env forbidden | throwError "Incomplete module closure"
  let .ok deps := dependencies env modules {} [``OctoberRecovery.Sharp.public_parity_gram]
    | throwError "Incomplete transitive dependency traversal"
  for n in forbidden do
    if deps.contains n then throwError "The common-table proof used a separately selected endpoint {n}"
  logInfo m!"Common-table proof bypasses all {forbidden.length} separately selected endpoints or assemblers"

end OctoberRecovery.Sharp.Audit
