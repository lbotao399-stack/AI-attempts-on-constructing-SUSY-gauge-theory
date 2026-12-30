import LatticeOpen.Scalar

/-! Prints the conditions inside the data types of `final_of_open_averaged` and `final_of_massless_averaged`: every field of a structure below these two statements that is a proposition. They are no hypotheses
of their own, so `#open_leaves` does not show them. The two theorems without `averaged` ask the five clauses of `Renorm` about the scalar instead of `scalar`, `odd`, `mirror`, `centred` of `AveragedRenorm`. `conditions.txt` lists them with their kind, and `verify.py` compares the two lists.

Left out: the open leaves themselves, and what the theorems do not ask for: `Energy.Choice` and `Selection` are given to `rest`, and the limit theories `Programme.limit` (`Mixture`) are free
data that no hypothesis uses. A field that is itself such a structure is replaced by its fields. The two equations inside `rest` (for `P.tr` and `D.a₀`) are no fields and are not shown. -/

open Lean Elab Command Meta in
elab "#conditions" : command => do
  let env ← getEnv
  let skip : List Name := [``LatticeGap.Final, ``LatticeDag.Energy.FamilyEstimates, ``LatticeOpen.OpenLeaves, ``LatticeOpen.MasslessLeaves, ``LatticeOpen.CommonLeaves,
    ``LatticeDag.Energy.Choice, ``LatticeGap.Selection, ``LatticeGap.Mixture]
  let own (c : Name) : Bool := [`LatticeGap, `LatticeDag, `LatticeOpen, `XuGap, `GoT].contains c.getRoot && !skip.contains c
  let mut todo : Array Name := #[]
  let mut names : Array Name := #[]
  for thm in [``LatticeOpen.final_of_open_averaged, ``LatticeOpen.final_of_massless_averaged] do
    let type := (← getConstInfo thm).type
    todo := todo ++ type.getUsedConstants
    -- hypotheses of the theorem that are propositions and no structure, without `rest`, which contains the leaves
    names := names ++ (← liftTermElabM (forallTelescope type fun xs _ => xs.filterMapM fun x => do
      let t ← inferType x
      let plain := match t.getAppFn.constName? with
        | some s => !isStructure env s
        | none => true
      let leaves := t.getUsedConstants.any fun c => c == ``LatticeOpen.OpenLeaves || c == ``LatticeOpen.MasslessLeaves
      if plain && !leaves && (← isProp t) then return some (`hypothesis ++ (← x.fvarId!.getUserName)) else return none))
  let mut seen : NameSet := {}
  while h : 0 < todo.size do
    let c := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains c || !own c then continue
    seen := seen.insert c
    let some info := env.find? c | continue
    if isStructure env c then
      let ctor := getStructureCtor env c
      let (found, used) ← liftTermElabM (forallTelescope ctor.type fun xs _ => do
        let mut found : Array Name := #[]
        let mut used : Array Name := #[]
        for x in xs[ctor.numParams:] do
          let t ← inferType x
          used := used ++ t.getUsedConstants
          let nested := match t.getAppFn.constName? with
            | some s => own s && isStructure env s
            | none => false
          if (← isProp t) && !nested then found := found.push (c ++ (← x.fvarId!.getUserName))
        return (found, used))
      names := names ++ found
      todo := todo ++ used
    else if let .defnInfo d := info then
      -- types and propositions are unfolded, other functions are not
      if ← liftTermElabM (forallTelescope info.type fun _ t => return t.isSort) then todo := todo ++ d.value.getUsedConstants
  for x in (names.map toString).qsort (· < ·) |>.toList.eraseDups do logInfo m!"condition {x}"

#conditions
