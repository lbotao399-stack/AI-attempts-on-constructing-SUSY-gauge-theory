import LatticeOpen.Selected

/-! Prints the conditions inside the data types of the present theorems with the averaged scalar, `NativeStages.final_of_open_averaged_stages` and `NativeStages.final_of_massless_averaged_stages`
(#2651, #2691, #2732, #2746, #2758, #2771, #2780 and #2844, GPT-6.3 Astra, operator Guo Shaoyang, and the index theorem in place of `ChargeTwo`). The walk is that of `Conditions.lean`, which does the same for the older theorems. That file and `conditions.txt` stay as they are, since other packages
compare their sources with them. `verify.py` checks that the present list is the older one without the four fields of `Energy.Formulas`
and with `NativeStages.StageData.turn`, which is a condition on the choice of the fields. The other fields of `StageData` are the open leaves. -/

open Lean Elab Command Meta in
elab "#conditions_left" : command => do
  let env ← getEnv
  let skip : List Name := [``LatticeGap.Final, ``PressureRatio.PressureFive, ``NativeStages.StageData, ``NativeStages.StageOpen, ``NativeStages.StageZero,
    ``LatticeDag.Energy.Choice, ``LatticeGap.Selection, ``LatticeGap.Mixture]
  let own (c : Name) : Bool := [`LatticeGap, `LatticeDag, `LatticeOpen, `XuGap, `GoT, `Recon, `RealSlopes, `VacuumShare, `PressureRatio, `SparseRunning, `ChargedWave, `MassScalar, `TraceSpin, `LatticeSymm, `AxialCurrent, `ChiralAlignment, `FrameRotations, `LatticeCharacter, `OrderedIndex, `IndexTransport, `WilsonCompare, `SplitIndex, `AffineLinks, `IndexFour, `LatticeLinks, `IndexRoot, `NativeStages, `NativeWindow, `NativeDelay, `NativeBound, `NativeFlow, `VisibleFlow, `LevelFlow, `ReadingFit, `ColumnTwist, `WeightTurn, `TrialShift, `FirstPeriod, `MagneticVacuum, `SlopeSelection, `ChargeSquare, `PeriodicTests, `FixedWords].contains c.getRoot && !skip.contains c
  let mut todo : Array Name := #[]
  let mut names : Array Name := #[]
  for thm in [``NativeStages.final_of_open_averaged_stages, ``NativeStages.final_of_massless_averaged_stages] do
    let type := (← getConstInfo thm).type
    todo := todo ++ type.getUsedConstants
    -- hypotheses of the theorem that are propositions and no structure, without `est` (the five leaves of `PressureRatio.FiveAt`) and `rest`, which contain the leaves
    names := names ++ (← liftTermElabM (forallTelescope type fun xs _ => xs.filterMapM fun x => do
      let t ← inferType x
      let plain := match t.getAppFn.constName? with
        | some s => !isStructure env s
        | none => true
      let leaves := t.getUsedConstants.any fun c => c == ``PressureRatio.PressureFive || c == ``NativeStages.StageOpen || c == ``NativeStages.StageZero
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
  unless (← getConstInfo ``NativeStages.StageData.turn).type.getUsedConstants.contains ``NullTwist.exteriorTest do throwError "unexpected type of turn"
  names := names.push ``NativeStages.StageData.turn
  for x in (names.map toString).qsort (· < ·) |>.toList.eraseDups do logInfo m!"left condition {x}"

#conditions_left
