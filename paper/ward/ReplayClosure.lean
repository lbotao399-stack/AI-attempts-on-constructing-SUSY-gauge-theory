import Lean4Lean.Replay

/-!
Command-line driver for Lean4Lean. Only Mathlib and its dependencies are
imported into the initial environment. Each project module is read as data,
in dependency order, and submitted to Lean4Lean.Replay.replay. There is no
elaboration of the project in this executable. This is verification tooling,
separate from the four proof modules.
-/
open Lean hiding Environment Exception
open Kernel

private structure State where
  env : Kernel.Environment
  done : NameSet := {}
  proved : NameSet := {}
  count : Nat := 0
  total : Nat := 0

private partial def visit (m : Name) (s : State) : IO State := do
  if s.done.contains m then return s
  let file ← findOLean m
  if ← (OLeanLevel.server.adjustFileName file).pathExists then
    throw <| IO.userError s!"expected single-part project module: {m}"
  let parts ← readModuleDataParts #[file]
  let some (data, _) := parts[0]? | throw <| IO.userError s!"missing data: {m}"
  let mut s := s
  for i in data.imports do
    s ← visit i.module s
  let mut items : Std.HashMap Name ConstantInfo := {}
  unless data.constNames.size == data.constants.size do
    throw <| IO.userError s!"incomplete data: {m}"
  for n in data.constNames, ci in data.constants do
    if items.contains n || n != ci.name then
      throw <| IO.userError s!"duplicate or mismatched constant: {m} {n}"
    if let some old := s.env.find? n then
      -- Some incomparable imports generate the same theorem. Compare its
      -- proof too, and never count a theorem from the trusted base.
      if let (ConstantInfo.thmInfo a, ConstantInfo.thmInfo b) := (old, ci) then
        if a.levelParams == b.levelParams && a.all == b.all &&
            a.type == b.type && a.value == b.value then
          if s.proved.contains n then
            IO.println s!"repeated {m} {n}"
            continue
          -- Two generated lemmas occur in the full Mathlib import too.
          -- Submit a fresh copy of the project's proof to Lean4Lean.
          if n == `ZMod.castHom.congr_simp || n == `finProdFinEquiv.eq_1 then
            let fresh := Name.appendCore (Name.appendCore `WardReplay m) n
            if s.env.contains fresh || items.contains fresh || b.value.getUsedConstants.contains n then
              throw <| IO.userError s!"invalid replay copy: {m} {n}"
            items := items.insert fresh (.thmInfo {b with name := fresh, all := [fresh]})
            IO.println s!"copy {m} {n} {fresh}"
            continue
      throw <| IO.userError s!"conflicting constant: {m} {n}"
    if let .axiomInfo _ := ci then
      throw <| IO.userError s!"project axiom: {m} {n}"
    if ci.isUnsafe then throw <| IO.userError s!"unsafe declaration: {m} {n}"
    -- Lean marks the executable helper for recursion as partial. Its total
    -- companion must itself be submitted to the checker in this module.
    if ci.isPartial then
      unless n == n.getPrefix.str "_unsafe_rec" &&
          data.constants.any (fun v => v.name == n.getPrefix && !v.isPartial && !v.isUnsafe) do
        throw <| IO.userError s!"partial declaration: {m} {n}"
      IO.println s!"skipped {m} {n}"
      continue
    items := items.insert n ci
  let (k, env) ← Lean4Lean.Replay.replay {newConstants := items} s.env
  let mut proved := s.proved
  for (n, ci) in items do
    unless env.contains n do throw <| IO.userError s!"not replayed: {m} {n}"
    if let .thmInfo _ := ci then
      proved := proved.insert n
      IO.println s!"theorem {m} {n}"
  IO.println s!"verified {m} {k}"
  (← IO.getStdout).flush
  return {env, proved, done := s.done.insert m, count := s.count+1, total := s.total+k}

def main (args : List String) : IO Unit := do
  if args.isEmpty then throw <| IO.userError "expected module names"
  initSearchPath (← findSysroot)
  let imports : Array Import := #[{module := `Mathlib}]
  let (_, base) ← (importModulesCore imports).run
  let env ← match Kernel.Environment.finalizeImport base imports `WardReplay 0 with
    | .ok e => pure e
    | .error e => throw <| IO.userError (← (e.toMessageData {}).toString)
  let mut s : State := {env, done := .ofList env.header.moduleNames.toList}
  for arg in args do
    let name := arg.toName
    if env.header.moduleNames.contains name then
      throw <| IO.userError s!"target is a base module: {name}"
    s ← visit name s
  if s.total == 0 then throw <| IO.userError "empty replay"
  IO.println s!"closed {s.count} modules {s.total} declarations"
  (← IO.getStdout).flush
