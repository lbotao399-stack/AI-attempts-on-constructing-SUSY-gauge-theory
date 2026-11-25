-- SPDX-License-Identifier: Apache-2.0
import OctoberSU2
import OctoberSU2Simple
import OctoberContinuum
import OctoberPositionParity
import SharpGramRoots
import OctoberProofGraph
import CombinedAcceptance
import OPECheck

namespace OctoberRecovery.AdvertisedRoots
open Lean Elab Command Meta

def pairs : List (Name × Name) := [
    (``OctoberRecovery.joint, ``YangMills.jointExistence),
    (``OctoberRecovery.detailed_construction, ``YangMills.constructed),
    (``OctoberRecovery.su2_simple, ``YangMills.su2Simple),
    (``OctoberRecovery.su2_theory, ``YangMills.su2Theory),
    (``OctoberRecovery.analytic_existence, ``YM.Nonperturbative.existence),
    (``OctoberRecovery.continuum, ``YM.Nonperturbative.continuum),
    (``OctoberRecovery.continuum_with_position_tests, ``YM.Nonperturbative.continuum_with_position_tests),
    (``OctoberRecovery.celestial, ``YM.Contacts.Solstice.celestial),
    (``OctoberRecovery.finite_leading, ``YM.Pert.Position.finite_leading),
    (``OctoberRecovery.normalized_four, ``YM.Pert.Position.normalized_four),
    (``OctoberRecovery.parityEndpoint, ``YM.Pert.Parity.parityEndpoint),
    (``OctoberRecovery.low_read, ``YM.Pert.Parity.low_read),
    (``OctoberRecovery.regulator_comparison, ``YM.Pert.Asymptotics.comparison),
    (``OctoberRecovery.Sharp.habitat, ``YM.SharpGram.habitat),
    (``OctoberRecovery.Sharp.inlet, ``YM.SharpGram.inletFirst),
    (``OctoberRecovery.Sharp.outlet, ``YM.SharpGram.outletFirst),
    (``OctoberRecovery.core_point, ``YM.Independent.Core.point)]

def committee : List (Name × Name) := [(``OctoberRecovery.combined, ``YMReview.Acceptance.combined_acceptance),
    (``OctoberRecovery.ope, ``YMReview.OPE.constructed)]

set_option maxHeartbeats 12000000 in
run_cmd liftTermElabM do
  let env ← getEnv
  let source ← IO.FS.readFile "verification/joint-headlines.txt"
  let manifest := (source.splitOn "\n").map (fun s => s.trimAscii.toString)
    |>.filter (· != "") |>.map String.toName
  unless pairs.map Prod.snd == manifest do throwError "Recovery list differs from the October manifest"
  let targets := pairs ++ committee
  let closed := [(``OctoberRecovery.joint, ``YangMills.jointExistence),
    (``OctoberRecovery.combined, ``YMReview.Acceptance.combined_acceptance),
    (``OctoberRecovery.ope, ``YMReview.OPE.constructed),
    (``OctoberRecovery.su2_theory, ``YangMills.su2Theory)]
  let analytic := [(``OctoberRecovery.analytic_existence, ``YM.Nonperturbative.existence),
    (``OctoberRecovery.detailed_construction, ``YangMills.constructed)]
  let forbidden := (closed ++ analytic).map Prod.snd ++ [``YM.Nonperturbative.continuum_with_position_tests,
    ``YM.Nonperturbative.continuum, ``YM.R2IGoals.fromFunded, ``YMReview.Acceptance.accepted_of_source,
    ``YM.Nonperturbative.contacts_on, ``YM.Independent.Core.of_receipts]
  let lower := [``OctoberRecovery.analytic_at_order, ``OctoberRecovery.funded_refinements,
    ``OctoberRecovery.select_wilson_run, ``YM.PertExtension.Running.extraction,
    ``YM.PhysicalNext.Repeat.Legato.Run.extractible17, ``YM.Extraction.Order.retained,
    ``YM.OPE.Nesting.uniform, ``OctoberRecovery.extracted_secants]
  let review := [``OctoberRecovery.accepted_from_source_witness, ``OctoberRecovery.finite_law_and_mass]
  let roots := targets.map Prod.fst ++ [``YMReview.OPE.constructed]
  let graph ← match ProofGraph.build env roots with
    | .ok graph => pure graph
    | .error message => throwError "Incomplete effective declaration graph: {message}"
  let readers : NameHashSet := (roots ++ [``YangMills.jointExistence]).foldl (fun s n => s.insert n) {}
  let mut ancestry : Std.HashMap Name NameHashSet := {}
  for n in (targets.map Prod.snd ++ forbidden ++ lower ++ review).eraseDups do
    let _ ← getConstInfo n
    ancestry := ancestry.insert n (ProofGraph.readersAmong graph readers n)
  for (replacement, original) in targets do
    let r ← getConstInfo replacement
    let o ← getConstInfo original
    unless r.levelParams.length == o.levelParams.length do throwError "Universe mismatch at {replacement}"
    let target := o.type.instantiateLevelParams o.levelParams (r.levelParams.map Level.param)
    unless ← isDefEq r.type target do throwError "Statement mismatch at {replacement}"
    if ancestry[original]!.contains replacement then
      throwError "{replacement} depends on the original {original}"
    let used := (targets.map Prod.snd).filter fun n => ancestry[n]!.contains replacement
    let listed := String.intercalate "," (used.map Name.toString)
    logInfo m!"OCTOBER_ORIGINAL_ROOTS {replacement} [{listed}]"
    let axioms ← collectAxioms replacement
    unless axioms.all ([`propext, `Classical.choice, `Quot.sound] : List Name).contains do
      throwError "Unexpected axiom at {replacement}: {axioms}"
    logInfo m!"Recovered {original} as {replacement}; same closed type, no reference to original; axioms {axioms}"
  for pair in closed ++ analytic do
    let required := lower ++ (if closed.contains pair then review else [])
    for supplier in required do
      unless ancestry[supplier]!.contains pair.1 do throwError "{pair.1} did not reach supplier {supplier}"
    for n in forbidden do
      if ancestry[n]!.contains pair.1 then throwError "{pair.1} used higher endpoint or assembler {n}"
    logInfo m!"{pair.1} matches {pair.2}; reached {required.length} suppliers and bypassed {forbidden.length} endpoints and assemblers"
  for n in [``YangMills.jointExistence, ``YangMills.constructed, ``YM.Nonperturbative.existence] do
    unless ancestry[n]!.contains ``YMReview.OPE.constructed do
      throwError "Published positive control did not reach {n}"
  unless ancestry[``YangMills.constructed]!.contains ``YangMills.jointExistence do
    throwError "Positive control missed original construction"
  logInfo "Positive control found the original joint, construction and analytic existence theorems"
  logInfo m!"Effective kernel dependency graph: {graph.declarations} declarations, {graph.edges} direct edges"
  logInfo m!"Checked {pairs.length} October manifest roots and {committee.length} committee roots"

end OctoberRecovery.AdvertisedRoots
