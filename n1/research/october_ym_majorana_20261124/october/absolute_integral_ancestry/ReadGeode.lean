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

private def edges (hashes list : String) : IO Unit := do
  let mut accepted : Std.HashSet UInt64 := {}
  for line in (← IO.FS.readFile hashes).splitOn "\n" do
    if !line.isEmpty then accepted := accepted.insert line.toNat!.toUInt64
  let stdout ← IO.getStdout
  for filename in ((← IO.FS.readFile list).splitOn "\n").filter (· != "") do
    let (mod, _region) ← readModuleData filename
    if mod.isModule || mod.constNames != mod.constants.map ConstantInfo.name then
      throw <| IO.userError s!"Module boundary mismatch in {filename}"
    for ci in mod.constants do
      let n := ci.name
      unless accepted.contains (hash n) do throw <| IO.userError s!"Missing name hash for {n}"
      let all := (references ci).toList.map hash |>.filter accepted.contains
      let ty := (references (.axiomInfo {toConstantVal := ci.toConstantVal, isUnsafe := false})).toList.map hash |>.filter accepted.contains
      stdout.putStrLn <| (toJson (toString (hash n), n.toString, ty.map toString, all.map toString)).compress

private def confirm (wantedFile objectFile : String) : IO Unit := do
  let json ← IO.ofExcept <| Json.parse (← IO.FS.readFile wantedFile)
  let rows ← IO.ofExcept <| fromJson? (α := List (String × List (Bool × String))) json
  let mut wanted : NameSet := {}
  for (printed, components) in rows do
    let n := components.foldl (init := Name.anonymous) fun acc (numeric, text) =>
      if numeric then Name.num acc text.toNat! else Name.str acc text
    unless n.toString == printed do throw <| IO.userError s!"Name conversion differs at {printed}"
    wanted := wanted.insert n
  let stdout ← IO.getStdout
  for filename in ((← IO.FS.readFile objectFile).splitOn "\n").filter (· != "") do
    let (mod, _region) ← readModuleData filename
    if mod.isModule then throw <| IO.userError filename
    for ci in mod.constants do
      let name := ci.name.toString
      unless wanted.contains ci.name do continue
      let all := (references ci).toList.filter wanted.contains |>.map Name.toString
      let ty := (references (.axiomInfo {toConstantVal := ci.toConstantVal, isUnsafe := false})).toList.filter wanted.contains |>.map Name.toString
      stdout.putStrLn <| (toJson (name, ty, all)).compress

def main : List String → IO Unit
  | ["edges", h, f] => edges h f
  | ["confirm", n, f] => confirm n f
  | _ => throw <| IO.userError "Expected edges or confirm with two input files"
