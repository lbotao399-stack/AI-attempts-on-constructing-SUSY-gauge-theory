import Lean

/-! List the public theorem declarations in specified imported modules.
The root list does not depend on the spelling of a theorem or a text search.
Private auxiliaries used by these theorems are followed by Replay.lean. -/
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  unless !args.isEmpty do throw (IO.userError "no modules")
  -- When a file contains only definitions, it may enter through a
  -- supplementary theorem. Match the direct imports of Replay exactly.
  -- The canonical home of a repeated equation can depend on this order.
  let imports := args.takeWhile (· != "--")
  let args := if args.contains "--" then args.drop (imports.length + 1) else args
  unless !imports.isEmpty && !args.isEmpty do throw (IO.userError "empty module list")
  let mut modules : NameSet := {}
  for m in imports do modules := modules.insert m.toName
  let env ← importModules (modules.toList.toArray.map fun m => {module := m}) {} 0
  for m in args do
    let some i := env.getModuleIdx? m.toName | throw (IO.userError s!"missing module {m}")
    let data := env.header.moduleData[i.toNat]!
    IO.println s!"MODULE {m}"
    for ci in data.constants do
      if ci matches .axiomInfo _ then
        throw (IO.userError s!"project axiom {ci.name}")
      if let .thmInfo thm := ci then
        let n := ci.name
        if !n.isInternal then
          let s := n.toString false
          unless s.toName == n && Syntax.decodeNameLit ("`" ++ s) == some n do
            throw (IO.userError s!"cannot serialize {n}")
          -- Incomparable imports may synthesize the same equation or congruence.
          -- Compare every copy, including its proof. Replay the canonical one.
          let some (.thmInfo other) := env.find? n | throw (IO.userError s!"missing {n}")
          unless thm.type == other.type && thm.value == other.value &&
              thm.levelParams == other.levelParams && thm.all == other.all do
            throw (IO.userError s!"conflicting theorem {m}:{n}")
          if env.getModuleIdxFor? n == some i then
            IO.println s!"THEOREM {m}:{s}"
          else
            IO.println s!"REPEAT {m}:{s}"
