-- SPDX-License-Identifier: Apache-2.0
import Lean.Environment
import Lean.Util.FoldConsts
import Lean.Data.Json.FromToJson.Basic

open Lean

/-- Lean's constant fold visits a projection receiver but omits the name of
    its structure. Include any such names absent from the ordinary fold. -/
private partial def projectionOwners (e : Expr) (seen : NameSet) : NameSet :=
  match e.find? (fun
    | .proj n _ _ => !seen.contains n
    | _ => false) with
  | some (.proj n _ _) => projectionOwners e (seen.insert n)
  | _ => seen

/-- Kernel names in types, bodies (including opaque bodies), projection
    heads, mutual inductive blocks, constructors and recursor reduction rules. -/
def references (ci : ConstantInfo) : NameSet := Id.run do
  let mut names := projectionOwners ci.type ci.getUsedConstantsAsSet
  if let some value := ci.value? (allowOpaque := true) then
    names := projectionOwners value names
  match ci with
  | .inductInfo info =>
    for n in info.all do names := names.insert n
    for n in info.ctors do names := names.insert n
  | .ctorInfo info => names := names.insert info.induct
  | .recInfo info =>
    for n in info.all do names := names.insert n
    for rule in info.rules do
      names := names.insert rule.ctor ++ rule.rhs.getUsedConstantsAsSet
      names := projectionOwners rule.rhs names
  | _ => pure ()
  return names

def main (args : List String) : IO Unit := do
  let [list] := args | throw <| IO.userError "Supply one object list"
  let files := ((← IO.FS.readFile list).splitOn "\n").filter (· != "")
  let mut names : NameSet := {}
  let mut atoms : Array (ModuleData × CompactedRegion) := #[]
  for filename in files do
    let (mod, region) ← readModuleData filename
    if mod.isModule then throw <| IO.userError s!"Module requires a parts-level reader: {filename}"
    if mod.constNames != mod.constants.map ConstantInfo.name then
      throw <| IO.userError s!"Constant header mismatch: {filename}"
    for n in mod.constNames do
      names := names.insert n
    atoms := atoms.push (mod,region)
  let mut records : Std.HashMap Name ConstantInfo := {}
  for (mod,_) in atoms do
    for ci in mod.constants do records := records.insert ci.name ci
  for (original, alternate) in [("YM.Independent.constructionRun","OctoberRecovery.source_run_selection"),
      ("YMReview.Acceptance.accepted_of_source","OctoberRecovery.accepted_from_source_witness")] do
    let some (.thmInfo a) := records[original.toName]? | throw <| IO.userError original
    let some (.thmInfo b) := records[alternate.toName]? | throw <| IO.userError alternate
    let expected := a.type.instantiateLevelParams a.levelParams (b.levelParams.map Level.param)
    unless a.levelParams.length == b.levelParams.length && expected == b.type do
      throw <| IO.userError s!"Raw theorem statement differs at {original} and {alternate}"
    IO.eprintln s!"MATCH {original} {alternate} alpha=true names_and_metadata={expected.equal b.type}"
  for (mod,_) in atoms do
    for ci in mod.constants do
      let all := (references ci).toList.filter names.contains
      let ty := (references (.axiomInfo {toConstantVal := ci.toConstantVal, isUnsafe := false})).toList.filter names.contains
      IO.println <| (toJson (ci.name.toString, ty.map Name.toString, all.map Name.toString)).compress
