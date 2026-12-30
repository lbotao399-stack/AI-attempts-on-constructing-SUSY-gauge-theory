import Paper.TargetTests
/-! Lists what a reader must understand to read `Paper.SuperYangMills`: every definition of this project that the
statement uses, directly or through other definitions. `receipt.py` runs this file. -/
open Lean Elab Command

/-- The constants that occur in the type and the value of a definition. Proofs are left out. -/
def used (env : Environment) (n : Name) : Array Name :=
  match env.find? n with
  | some (.thmInfo i) => i.type.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some i => i.type.getUsedConstants ++ (i.value?.map (·.getUsedConstants)).getD #[]
  | none => #[]
/-- The module in which a constant is declared. -/
def home (env : Environment) (n : Name) : Name := ((env.getModuleIdxFor? n).map (env.header.moduleNames[·.toNat]!)).getD .anonymous

run_cmd do
  let env ← getEnv
  let ours := fun n => [`Paper,`YM,`GaugeFieldConstruction].contains (home env n).getRoot
  let mut todo := #[`Paper.SuperYangMills]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!; todo := todo.pop
    if seen.contains n || !ours n then continue
    seen := seen.insert n
    todo := todo ++ used env n
  for n in seen.toList do
    if let some r ← findDeclarationRanges? n then
      if (← liftCoreM (Meta.isInstance n)) || (env.find? n matches some (.thmInfo _) | some (.ctorInfo _) | some (.recInfo _)) || env.isProjectionFn n || isCasesOnRecursor env n || n.isInternal then continue
      let doc := (← findDocString? env n).isSome
      IO.println s!"DEF {n} {home env n} {r.range.pos.line} {r.range.endPos.line} {doc}"
  for (n,i) in env.constants.map₁.toList do
    if (`Paper).isPrefixOf n && (n.toString.startsWith "Paper.test_") && i matches .thmInfo _ && !n.isInternal then
      let ax ← liftCoreM (collectAxioms n)
      IO.println s!"TEST {n} {ax.toList}"
