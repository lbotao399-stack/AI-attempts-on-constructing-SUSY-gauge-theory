import Lean.Environment
import Lean.Util.FoldConsts

open Lean

private def moduleFile (root : System.FilePath) (owner : String) : System.FilePath :=
  root / (owner.replace "." "/" ++ ".olean")

private def emitModule (root : System.FilePath) (owner : String)
    (wanted : Std.HashSet String) (out : IO.FS.Stream) : IO Unit := do
  let file := moduleFile root owner
  let (moduleData, _region) ← readModuleData file
  let mut found := 0
  for ci in moduleData.constants do
    let key := ci.name.toString
    if !wanted.contains key then continue
    found := found + 1
    let mut refs := ci.getUsedConstantsAsSet
    if let .inductInfo val := ci then
      for other in val.all do refs := refs.insert other
    let items := refs.toArray.map Name.toString
    out.putStrLn (String.intercalate "\t" (key :: items.toList))
  unless found == wanted.size do
    throw <| IO.userError s!"missing or repeated declaration: {owner}, requested={wanted.size}, found={found}"

private def theoremAt (root : System.FilePath) (owner key : String) : IO (TheoremVal × CompactedRegion) := do
  let (data, region) ← readModuleData (moduleFile root owner)
  let some ci := data.constants.find? (fun c => c.name.toString == key)
    | throw <| IO.userError s!"missing theorem {owner} {key}"
  let .thmInfo v := ci | throw <| IO.userError s!"expected theorem {owner} {key}"
  return (v, region)

def main (args : List String) : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  if let ["--inventory", root] := args then
    repeat
      let line ← input.getLine
      if line.isEmpty then break
      let owner := line.trimAsciiEnd.toString
      let (data, _region) ← readModuleData (moduleFile root owner)
      output.putStrLn (String.intercalate "\t" ("imports" :: owner :: (data.imports.map (·.module.toString)).toList))
      let keys := data.constants.map fun c => (if c matches .thmInfo _ then "T" else if c matches .axiomInfo _ then "A" else "D") ++ c.name.toString
      let keys := keys ++ data.extraConstNames.map fun n => "X" ++ n.toString
      output.putStrLn (String.intercalate "\t" ("declarations" :: owner :: keys.toList))
    return
  if let ["--duplicates", root] := args then
    repeat
      let line ← input.getLine
      if line.isEmpty then break
      let [first, later, key] := line.trimAsciiEnd.toString.splitOn "\t"
        | throw <| IO.userError "Expected first module, later module and theorem"
      let (a, _ra) ← theoremAt root first key
      let (b, _rb) ← theoremAt root later key
      unless a.name == b.name && a.type == b.type && a.levelParams == b.levelParams && a.all == b.all do
        throw <| IO.userError s!"incompatible repeated theorem {key} in {first} {later}"
      output.putStrLn s!"{key}\t{first}\t{later}\t{a.value == b.value}"
    return
  let [root] := args | throw <| IO.userError "Expected public object directory"
  let mut owner := ""
  let mut wanted : Std.HashSet String := {}
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let [next, key] := line.trimAsciiEnd.toString.splitOn "\t"
      | throw <| IO.userError "Expected module and declaration"
    if !owner.isEmpty && owner != next then
      emitModule root owner wanted output
      wanted := {}
    owner := next
    if wanted.contains key then throw <| IO.userError s!"duplicate input: {key}"
    wanted := wanted.insert key
  if !owner.isEmpty then emitModule root owner wanted output
