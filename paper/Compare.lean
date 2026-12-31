import Lean

/-! # Compare the elaborated November and adjoint declarations

Import only the adjoint project. Read the independently built November objects
as data, never as imports. Match by module and declaration name. Compare Lean
expressions up to alpha equivalence. Reference edges let the caller distinguish
a changed proof from a reference to a changed definition. -/
open Lean

private def home (env : Environment) (n : Name) : Name :=
  ((env.getModuleIdxFor? n).map (env.header.moduleNames[·.toNat]!)).getD .anonymous

private def sameShape : ConstantInfo → ConstantInfo → Bool
  | .inductInfo u, .inductInfo v =>
    u.numParams == v.numParams && u.numIndices == v.numIndices &&
    u.all == v.all && u.ctors == v.ctors && u.numNested == v.numNested &&
    u.isRec == v.isRec && u.isReflexive == v.isReflexive && u.isUnsafe == v.isUnsafe
  | .ctorInfo u, .ctorInfo v => u == v
  | .recInfo u, .recInfo v => u == v
  | .defnInfo u, .defnInfo v => u.safety == v.safety && u.all == v.all
  | .thmInfo u, .thmInfo v => u.all == v.all
  | .opaqueInfo u, .opaqueInfo v => u.isUnsafe == v.isUnsafe && u.all == v.all
  | _, _ => false

private def difference (ci : ConstantInfo) (old : Option ConstantInfo) : String :=
  match old with
  | none => "absent"
  | some c =>
    if ci.levelParams != c.levelParams || ci.type != c.type then "type"
    else if ci.value? (allowOpaque := true) != c.value? (allowOpaque := true) then "body"
    else if !sameShape ci c then "shape"
    else "same"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let stdin ← IO.getStdin
  let mut project : NameSet := {}
  let mut original : NameSet := {}
  let mut before : Std.HashMap (Name × Name) ConstantInfo := {}
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    match line.trimAscii.toString.splitOn "\t" with
    | [name] => project := project.insert name.toName
    | [name, file] =>
      let (data, _) ← readModuleData file
      let m := name.toName
      original := original.insert m
      for ci in data.constants do
        if ci.isAxiom then throw (IO.userError s!"donor axiom {ci.name}")
        before := before.insert (m, ci.name) ci
    | _ => throw (IO.userError "expected a module or an object path")
  let mut mods : NameSet := {}
  let mut goals := #[]
  for arg in args do
    let [m,n] := arg.splitOn ":" | throw (IO.userError s!"bad root {arg}")
    mods := mods.insert m.toName
    goals := goals.push (m.toName,n.toName)
  let env ← importModules (mods.toList.toArray.map fun m => {module := m}) {} 0
  for (m,n) in goals do
    unless home env n == m && project.contains m.getRoot do
      throw (IO.userError s!"wrong source for {n}")
  let mut seen : Std.HashSet Name := {}
  let mut todo := goals.map Prod.snd
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let m := home env n
    let some ci := env.find? n | throw (IO.userError s!"missing {n}")
    let sameModule := original.contains m
    let status := if sameModule then difference ci before[(m,n)]? else "outside"
    let kind := if ci.isTheorem then "theorem" else "other"
    let ty := ci.type.getUsedConstantsAsSet
    let mut deps := ci.getUsedConstantsAsSet
    if let .inductInfo v := ci then deps := deps ++ .ofList v.all
    let mut inputs := #[]
    let mut terms := #[]
    for d in deps do
      if project.contains (home env d).getRoot then
        todo := todo.push d
        if ty.contains d then inputs := inputs.push d.toString
        else terms := terms.push d.toString
    let fields := #[n.toString,m.toString,kind,status,toString inputs.size] ++ inputs ++ terms
    IO.println (String.intercalate "\t" fields.toList)
  IO.println s!"DONE\t{goals.size}\t{seen.size}\t{original.size}"
