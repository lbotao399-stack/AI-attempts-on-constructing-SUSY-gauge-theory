import Lean

/-! # Which project sources contribute to each statement and proof?

Count a theorem used on the boundary when a Paper declaration directly
refers to a theorem from another project module. The two searches start
from the statement and the whole declaration respectively. They stop
at the imported Lean and library modules. Replay.lean separately checks
the full kernel closure without this stopping rule. -/
open Lean

private def home (env : Environment) (n : Name) : Name :=
  ((env.getModuleIdxFor? n).map (env.header.moduleNames[·.toNat]!)).getD .anonymous

private def traceInputs (env : Environment) (project : NameSet) (root : Name)
    (statement : Bool) : IO Unit := do
  let mut todo := #[root]
  let mut seen : Std.HashSet Name := {}
  let mut files : NameSet := {}
  let mut used : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let m := home env n
    unless project.contains m do continue
    let some info := env.find? n | throw (IO.userError s!"missing declaration {n}")
    files := files.insert m
    let deps := if statement && n == root then info.type.getUsedConstants
      else info.getUsedConstantsAsSet.toList.toArray
    for d in deps do
      let source := home env d
      if !project.contains source then continue
      todo := todo.push d
      if m.getRoot == `Paper && source.getRoot != `Paper then
        if env.find? d matches some (.thmInfo _) then used := used.insert d
    if let .inductInfo i := info then todo := todo ++ i.all.toArray
  let part := if statement then "TYPE" else "ALL"
  for f in files.toList do IO.println s!"MODULE\t{root}\t{part}\t{f}"
  for n in used.toList do IO.println s!"INPUT\t{root}\t{part}\t{home env n}\t{n}"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let stdin ← IO.getStdin
  let mut project : NameSet := {}
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    project := project.insert line.trimAscii.toString.toName
  let mut imports := #[]
  let mut goals := #[]
  for arg in args do
    let [m,n] := arg.splitOn ":" | throw (IO.userError s!"invalid argument {arg}")
    imports := imports.push ({module := m.toName} : Import)
    goals := goals.push (m.toName,n.toName)
  let env ← importModules imports {} 0
  for (m,n) in goals do
    unless home env n == m && project.contains m && (env.find? n matches some (.thmInfo _)) do
      throw (IO.userError s!"wrong home or kind for {n}")
    traceInputs env project n true
    traceInputs env project n false
    IO.println s!"DONE\t{n}"
