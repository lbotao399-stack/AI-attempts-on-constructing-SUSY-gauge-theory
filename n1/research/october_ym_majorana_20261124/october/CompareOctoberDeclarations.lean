-- SPDX-License-Identifier: Apache-2.0
import Lean

open Lean

deriving instance BEq for QuotKind
deriving instance BEq for QuotVal
deriving instance BEq for InductiveVal
deriving instance BEq for ConstantInfo

private def sameConstant (a b : ConstantInfo) : Bool := Id.run do
  unless a == b && a.type.equal b.type do return false
  match a.value? true, b.value? true with
  | some x, some y => unless x.equal y do return false
  | none, none => pure ()
  | _, _ => return false
  if let .recInfo x := a then
    let .recInfo y := b | return false
    for (l, r) in x.rules.zip y.rules do
      unless l.rhs.equal r.rhs do return false
  return true

private def compareFiles (release build : System.FilePath) (file : String) : IO Unit := do
  let (a, _ra) ← readModuleData (release / file)
  let (b, _rb) ← readModuleData (build / file)
  unless a.isModule == b.isModule && a.imports == b.imports &&
      a.constNames == b.constNames && a.extraConstNames == b.extraConstNames &&
      a.entries.map (fun (n, v) => (n, v.size)) == b.entries.map (fun (n, v) => (n, v.size)) do
    throw <| IO.userError s!"Module header differs: {file}"
  unless a.constants.size == b.constants.size do throw <| IO.userError s!"Declaration count differs: {file}"
  for i in [:a.constants.size] do
    unless sameConstant a.constants[i]! b.constants[i]! do
      throw <| IO.userError s!"Declaration differs: {file} at {a.constants[i]!.name}"
  IO.println s!"MATCH {a.constants.size} {file}"

def main (args : List String) : IO Unit := do
  let release :: build :: files := args | throw <| IO.userError "Expected release build file..."
  if files.isEmpty then throw <| IO.userError "Empty object list"
  for file in files do compareFiles release build file
