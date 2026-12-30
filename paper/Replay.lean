import Lean
import Lean.Replay

/-! # Replay the actual dependency closure from an empty Lean environment

Take module:name arguments. Only the target is a definition.
Read private proof terms too. A constant
must come with its whole dependency closure, including mutual inductives.
All types and bodies must be present after a fresh kernel replay.
This uses Lean's own kernel and does not certify the intended physics. -/
open Lean

private def home (env : Environment) (n : Name) : Name :=
  ((env.getModuleIdxFor? n).map (env.header.moduleNames[·.toNat]!)).getD .anonymous

private def inputs (env : Environment) (roots : Array Name) :
    IO (Std.HashMap Name ConstantInfo) := do
  let mut todo := roots
  let mut seen : Std.HashMap Name ConstantInfo := {}
  let mut mods : NameSet := {}
  let mut axs : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    let some ci := env.find? n | throw (IO.userError s!"missing dependency {n}")
    if ci.isUnsafe || ci.isPartial then
      throw (IO.userError s!"cannot replay unsafe or partial declaration {n}")
    match ci with
    | .axiomInfo _ =>
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw (IO.userError s!"unexpected axiom {n}")
      axs := axs.insert n
    | .inductInfo info => todo := todo ++ info.all.toArray
    | _ => pure ()
    seen := seen.insert n ci
    mods := mods.insert (home env n)
    todo := todo ++ ci.getUsedConstantsAsSet.toList.toArray
  for m in mods.toList do IO.println s!"MODULE {m}"
  for n in axs.toList do IO.println s!"AXIOM {n}"
  IO.println s!"CLOSURE {seen.size} declarations in {mods.size} modules"
  (← IO.getStdout).flush
  return seen

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  unless !args.isEmpty do throw (IO.userError "expected module:theorem arguments")
  let mut modules : NameSet := {}
  let mut goals := #[]
  for arg in args do
    let [m,n] := arg.splitOn ":" | throw (IO.userError s!"invalid argument {arg}")
    modules := modules.insert m.toName
    goals := goals.push (m.toName,n.toName)
  let imports := modules.toList.toArray.map fun m => ({module := m} : Import)
  let env ← importModules imports {} 0
  for (m,n) in goals do
    let valid := if n == `Paper.SuperYangMills then env.find? n matches some (.defnInfo _)
      else env.find? n matches some (.thmInfo _)
    unless home env n == m && valid do
      throw (IO.userError s!"wrong module or declaration kind for {m}:{n}")
  let constants ← inputs env (goals.map Prod.snd)
  let replayed ← (← mkEmptyEnvironment 0).replay constants
  -- Replayed declarations live in the kernel's second map, not the table
  -- of elaborator imports. Check every type in the resulting kernel directly.
  for (n,ci) in constants do
    let some decl := replayed.toKernelEnv.find? n | throw (IO.userError s!"not replayed: {n}")
    unless decl.type == ci.type && decl.levelParams == ci.levelParams &&
        decl.value? (allowOpaque := true) == ci.value? (allowOpaque := true) do
      throw (IO.userError s!"replayed declaration differs: {n}")
  for (m,n) in goals do
    unless constants.contains n do throw (IO.userError s!"missing root {n}")
    IO.println s!"CHECK {m}:{n}"
  IO.println s!"PASS {goals.size} roots replayed from an empty Lean environment"
