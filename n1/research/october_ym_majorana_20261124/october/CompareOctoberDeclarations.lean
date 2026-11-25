-- SPDX-License-Identifier: Apache-2.0
import OctoberObjectEquality

open Lean OctoberRecovery.ObjectComparison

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
