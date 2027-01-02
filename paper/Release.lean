import Lean

/-! Read the November source headers with Lean's own parser, without loading
any of the archived modules. One line per source, tab-separated. -/
open Lean

def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "expected the release directory")
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let name := line.trimAscii.toString
    let file := System.FilePath.mk root / name
    let header ← Lean.parseImports' (← IO.FS.readFile file) file.toString
    let modules := header.imports.toList.map (fun i => i.module.toString false)
    IO.println (String.intercalate "\t" (name :: modules))
