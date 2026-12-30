import LatticeOpen.Massless

/-! Prints the open leaves of the two root theorems, that is the fields of their structures, and checks that the conclusion of both is `LatticeGap.Final` and that the structures occur in them.
The words in the first column: `family`, `programme` for `final_of_open`, `massless` for the leaves about one programme in `final_of_massless`. -/

open Lean Elab Command Meta in
elab "#open_leaves" : command => do
  let env ← getEnv
  for (thm, groups) in [(``LatticeOpen.final_of_open, [("family", ``LatticeDag.Energy.FamilyEstimates), ("programme", ``LatticeOpen.OpenLeaves)]),
      (``LatticeOpen.final_of_massless, [("", ``LatticeDag.Energy.FamilyEstimates), ("massless", ``LatticeOpen.MasslessLeaves)])] do
    let type := (← getConstInfo thm).type
    let last ← liftTermElabM (forallTelescope type fun _ t => return t.isConstOf ``LatticeGap.Final)
    unless last do throwError "the conclusion of {thm} is not LatticeGap.Final"
    for (group, s) in groups do
      unless type.getUsedConstants.contains s do throwError "{s} is not a hypothesis of {thm}"
      unless group.isEmpty do
        for f in getStructureFieldsFlattened env s (includeSubobjectFields := false) do logInfo m!"open {group} {f}"
  if (← getConstInfo ``LatticeOpen.final_of_massless).type.getUsedConstants.any fun c => c == ``LatticeOpen.OpenLeaves || c == ``LatticeDag.Ordered.MassComparisonO || c == ``LatticeDag.Ordered.ContactBounded then
    throwError "final_of_massless mentions a leaf about positive mass"

#open_leaves
