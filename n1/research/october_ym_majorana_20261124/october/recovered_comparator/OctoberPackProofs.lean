-- SPDX-License-Identifier: Apache-2.0
import OctoberProofGraph

/-! Serialize only the effective declarations reached by the three public
answers. The output is input to the committee's unmodified exporter and
Comparator. Writing a module does not certify any declaration. -/
namespace OctoberRecovery.Packed
open Lean Elab Command

private def library (moduleName : Name) : Bool :=
  [`Init, `Std, `Lean, `Lake, `Mathlib, `Batteries, `Qq, `Aesop,
   `ProofWidgets, `ImportGraph, `LeanSearchClient, `Plausible, `Cli].any
    (·.isPrefixOf moduleName)

private def pairsFromVerdict (count : Nat) (lines : List String) : CommandElabM (Std.HashMap Name Name) := do
  let mut pairs := {}
  let mut proofs : NameSet := {}
  for line in lines do
    if line.startsWith "KERNEL_REPLACED " then
      let ["KERNEL_REPLACED", original, "BY", proof] := line.splitOn " "
        | throwError "Malformed replacement row: {line}"
      if pairs.contains original.toName || proofs.contains proof.toName then
        throwError "Duplicate replacement: {line}"
      pairs := pairs.insert original.toName proof.toName
      proofs := proofs.insert proof.toName
  unless pairs.size == count do throwError "Expected {count} distinct replacement pairs"
  return pairs

/-- Comparator freezes dependencies of each target statement, including the bodies of
    theorems used in types. `references` also follows projection owners and mutual blocks.
    Library constants come from the unchanged Lean and Mathlib modules. -/
private def frozenDependencies (env : Environment) (roots : Array Name) : CommandElabM NameSet := do
  let mut pending := roots
  let mut seen : NameSet := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ix := env.getModuleIdxFor? n | throwError "Missing frozen dependency {n}"
    unless library env.header.modules[ix]!.module do
      let some ci := env.checked.get.find? n | throwError "Missing original declaration {n}"
      if roots.contains n then
        pending := pending ++ ci.type.getUsedConstants
      else
        pending := pending ++ (ProofGraph.references ci).toArray
  for n in roots do seen := seen.erase n
  return seen

run_cmd do
  let some verdict ← IO.getEnv "OCTOBER_KERNEL_VERDICT" | throwError "Missing kernel verdict path"
  let some target ← IO.getEnv "OCTOBER_PACKED_OBJECT" | throwError "Missing output object path"
  if ← System.FilePath.pathExists target then throwError "Output object already exists"
  let selection := (← IO.getEnv "OCTOBER_PACK_SUITE").getD "37"
  let (count, imports) : Nat × Array Import ← match selection with
    | "37" => pure (37, #[{module := `OctoberJoint36Replay}, {module := `OctoberMeadowCashier}])
    | "39" => pure (39, #[{module := `OctoberJoint39Replay}])
    | "40" => pure (40, #[{module := `OctoberJoint40Replay}])
    | "41" => pure (41, #[{module := `OctoberJoint41Replay}])
    | "93" => pure (93, #[{module := `OctoberJoint93Replay}])
    | "89" => pure (89, #[{module := `OctoberJoint89Replay}])
    | "87" => pure (87, #[{module := `OctoberJoint87Replay}])
    | "86" => pure (86, #[{module := `OctoberJoint86Replay}])
    | "85" => pure (85, #[{module := `OctoberJoint85Replay}])
    | "83" => pure (83, #[{module := `OctoberJoint83Replay}])
    | "79" => pure (79, #[{module := `OctoberJoint79Replay}])
    | "77" => pure (77, #[{module := `OctoberJoint77Replay}])
    | "74" => pure (74, #[{module := `OctoberJoint74Replay}])
    | "72" => pure (72, #[{module := `OctoberJoint72Replay}])
    | "69" => pure (69, #[{module := `OctoberJoint69Replay}])
    | "67" => pure (67, #[{module := `OctoberJoint67Replay}])
    | "65" => pure (65, #[{module := `OctoberJoint65Replay}])
    | "55" => pure (55, #[{module := `OctoberJoint55Replay}])
    | "51" => pure (51, #[{module := `OctoberJoint51Replay}])
    | "50" => pure (50, #[{module := `OctoberJoint50Replay}])
    | "46" => pure (46, #[{module := `OctoberJoint46Replay}])
    | "45" => pure (45, #[{module := `OctoberJoint45Replay}])
    | "44" => pure (44, #[{module := `OctoberJoint44Replay}])
    | "43" => pure (43, #[{module := `OctoberJoint43Replay}])
    | _ => throwError "Unknown October kernel suite: {selection}"
  let replacements ← pairsFromVerdict count ((← IO.FS.readFile verdict).splitOn "\n")
  let imported ← liftIO <| importModules imports {}
  let env := imported.setExporting false
  -- The committee exporter emits each inductive together with every recursor
  -- belonging to its mutual block, including recursors unused by the roots.
  let mut recursors : NameMap NameSet := {}
  for (_, ci) in env.constants do
    if let .recInfo recVal := ci then
      for ind in recVal.all do
        recursors := recursors.alter ind fun names =>
          some ((names.getD {}).insert recVal.name)
  let roots := #[`YangMills.jointExistence, `YMReview.Acceptance.combined_acceptance,
                 `YMReview.OPE.constructed]
  let frozen ← frozenDependencies env roots
  let mut retained : NameSet := {}
  let mut pending := roots
  let mut visited : NameSet := {}
  let mut boundary : NameSet := {}
  let mut applied : NameSet := {}
  let mut constants := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if visited.contains n then continue
    visited := visited.insert n
    let some ix := env.getModuleIdxFor? n | throwError "Missing owner of {n}"
    let owner := env.header.modules[ix]!.module
    if library owner then
      boundary := boundary.insert owner
      continue
    let some ci := env.checked.get.find? n | throwError "Missing declaration {n}"
    if ci.isUnsafe || ci.isPartial || ci.isAxiom then throwError "Unsupported project declaration {n}"
    let replacement := if frozen.contains n then none else replacements[n]?
    if frozen.contains n && replacements.contains n then retained := retained.insert n
    let effective ← match replacement with
      | none => pure ci
      | some alt => do
        let .thmInfo original := ci | throwError "Expected a theorem at {n}"
        let some (.thmInfo proof) := env.checked.get.find? alt | throwError "No proof for {n}"
        unless proof.levelParams.length == original.levelParams.length do
          throwError "Universe mismatch at {n}"
        pure (.thmInfo {original with value := mkConst alt (original.levelParams.map Level.param)})
    if replacement.isSome then applied := applied.insert n
    constants := constants.push effective
    pending := pending ++ (ProofGraph.references effective).toArray
    if let .inductInfo ind := effective then
      let rules := (recursors.find? ind.name).getD {}
      if !ind.ctors.isEmpty && rules.isEmpty then
        throwError "Missing October exporter recursors for {ind.name}"
      pending := pending ++ rules.toArray
  let imports := boundary.toArray.map fun n => ({module := n} : Import)
  let data : ModuleData := {
    isModule := false
    imports := imports
    constants := constants
    constNames := constants.map (·.name)
    extraConstNames := #[]
    entries := #[]
  }
  liftIO <| saveModuleData target `OctoberRecoveredProofs data
  logInfo m!"PACKED_PUBLIC_ROOTS roots={roots.size} declarations={constants.size} library_imports={imports.size} effective_replacements={applied.size}"
  for n in retained do logInfo m!"PACKED_FROZEN {n}"
  for n in applied do logInfo m!"PACKED_REPLACED {n} BY {replacements[n]!}"

end OctoberRecovery.Packed
