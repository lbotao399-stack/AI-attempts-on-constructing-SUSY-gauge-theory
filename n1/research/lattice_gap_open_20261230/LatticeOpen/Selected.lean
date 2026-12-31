import LatticeOpen.Weaker
import SlopeSelection.Final
import FirstPeriod.Final

/-!
# The open leaves left by the shorter root theorems

#2368 (GPT-6.3, operator Guo Shaoyang) selects the couplings and periods without `EnergyGrowth`.
#2414 (GPT-6.3 Astra, operator Guo Shaoyang) proves `RSquareHalf` from the other leaves of the same programme.
#2463 (GPT-6.3 Astra, operator Guo Shaoyang) uses `ManyFieldsO` for one fixed word at a time. Then `FilledCellsO` is not needed, and
the contact estimate at mass 0 is `ContactIsLowerN`: the number of derivatives may depend on the number of fields.
#2510 (GPT-6.3 Astra, operator Guo Shaoyang) asks for `PeriodicTests.Pointwise` in place of `PeriodicEstimate`.
#2528 (GPT-6.3 Astra, operator Guo Shaoyang) asks for `MagneticVacuum.Signal` in place of `TwistedPair`.
#2545 (GPT-6.3 Astra, operator Guo Shaoyang) asks for one lower bound for each retained period, `FirstPeriod.PointFloor`,
in place of the two leaves `ScalarShift` and `SmallBoxes`.
Here we also use two weaker forms of `Weaker.lean`. The older root theorems stay as they are.
-/

noncomputable section

open Filter Set GoT GoT.Theory LatticeGap LatticeDag LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Split LatticeDag.NameList LatticeDag.Construct

namespace LatticeOpen

variable {fam : CouplingFamily} {S : Energy.Disk fam} {W : ℕ → ℕ → ℂ → ℂ} {l K : ℕ} {C₁ : ℝ}

/-- `FirstPeriod.Six` with two estimates in the weaker form of `Weaker.lean`. -/
structure SelectedEstimates (S : Energy.Disk fam) (l K : ℕ) (C₁ : ℝ) : Prop where
  bound : Energy.PartitionBound S
  twist : TwistDense S
  point : FirstPeriod.PointFloor S (l * K)
  coupling : Energy.CouplingRate S
  shift : ShiftBounds fam l K C₁
  sign : Energy.EnergyNonneg S

/-- The weaker forms are enough, as in `WeakEstimates.strong`. -/
theorem SelectedEstimates.six (h : SelectedEstimates S l K C₁) (form : Energy.Formulas S W) (h0 : 0 < C₁) : FirstPeriod.Six S l K C₁ := by
  have size := Energy.partitionSize form Recon.partitionHolomorphic h.coupling h.bound
  obtain ⟨D, sub, dense, twist⟩ := h.twist
  exact ⟨h.bound, PhysicalSector.twist_dense size sub dense twist, h.point, h.coupling,
    (PhysicalSector.shift_iff (bareOf S form) h.coupling h0).mpr h.shift, h.sign⟩

/-- They do not ask for more than the six estimates. -/
theorem selected_of_six (h : FirstPeriod.Six S l K C₁) (form : Energy.Formulas S W) (h0 : 0 < C₁) : SelectedEstimates S l K C₁ :=
  ⟨h.bound, ⟨fam.I, Subset.rfl, subset_closure, h.twist⟩, h.point, h.coupling, (PhysicalSector.shift_iff (bareOf S form) h.coupling h0).mp h.shift, h.sign⟩

/-- `FirstPeriod.final_of_open_six` with two estimates in the weaker form. -/
theorem final_of_open_selected {fam : CouplingFamily} {j l K : ℕ} (lat : Energy.Lattices fam j l) (hK : 0 < K) (S : Energy.Disk fam) {C₁ : ℝ} (h0 : 0 < C₁)
    (hI : fam.lo + 4 * C₁ ≤ fam.hi) {W : ℕ → ℕ → ℂ → ℂ} (form : Energy.Formulas S W) (est : SelectedEstimates S l K C₁) {Q : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂MeasureTheory.volume.restrict (Energy.cut fam h0 (Recon.room h0 hI)).I, Q n δ)
    (rest : ∀ δ ∈ (Energy.cut fam h0 (Recon.room h0 hI)).I, (∀ n, Q n δ) → ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c), Energy.Choice ((fam.tr δ).sub p c hp hc) →
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'), massless P.tr = massless (((fam.tr δ).sub p c hp hc).sub p' c' hp' hc') ∧
        ∃ op D X n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ OneMap.Renorm X D ∧ ListConditions n ∧ Recon.Quarter.QuarterConditions P.R n ∧ MagneticVacuum.OpenRest P op D X n o) : Final :=
  FirstPeriod.final_of_open_six lat hK S h0 hI form (est.six form h0) cond rest

/-- `FirstPeriod.final_of_massless_six` with two estimates in the weaker form. -/
theorem final_of_massless_selected {fam : CouplingFamily} {j l K : ℕ} (lat : Energy.Lattices fam j l) (hK : 0 < K) (S : Energy.Disk fam) {C₁ : ℝ} (h0 : 0 < C₁)
    (hI : fam.lo + 4 * C₁ ≤ fam.hi) {W : ℕ → ℕ → ℂ → ℂ} (form : Energy.Formulas S W) (est : SelectedEstimates S l K C₁) {Q : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂MeasureTheory.volume.restrict (Energy.cut fam h0 (Recon.room h0 hI)).I, Q n δ)
    (rest : ∀ δ ∈ (Energy.cut fam h0 (Recon.room h0 hI)).I, (∀ n, Q n δ) → ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c), Energy.Choice ((fam.tr δ).sub p c hp hc) →
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'), massless P.tr = massless (((fam.tr δ).sub p c hp hc).sub p' c' hp' hc') ∧
        ∃ op D X n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ OneMap.Renorm X D ∧ ListConditions n ∧ Recon.Quarter.QuarterConditions P.R n ∧ Massless P D o ∧ MagneticVacuum.ZeroRest P op D X n o) : Final :=
  FirstPeriod.final_of_massless_six lat hK S h0 hI form (est.six form h0) cond rest

end LatticeOpen

/-! Compare the four statements with the older roots and print the leaves of the two theorems of `FirstPeriod`. -/

open Lean Elab Command Meta in
elab "#open_leaves_left" : command => do
  let env ← getEnv
  let fields := fun s => getStructureFieldsFlattened env s (includeSubobjectFields := false)
  for (rest, leaves, old, root, weak) in [
      (``MagneticVacuum.OpenRest, ``LatticeOpen.OpenLeaves, ``LatticeOpen.final_of_open, ``FirstPeriod.final_of_open_six, ``LatticeOpen.final_of_open_selected),
      (``MagneticVacuum.ZeroRest, ``LatticeOpen.MasslessLeaves, ``LatticeOpen.final_of_massless, ``FirstPeriod.final_of_massless_six, ``LatticeOpen.final_of_massless_selected)] do
    for (new, est) in [(root, ``FirstPeriod.Six), (weak, ``LatticeOpen.SelectedEstimates)] do
      let t := (← getConstInfo new).type
      unless t.getUsedConstants.contains est && t.getUsedConstants.contains rest do
        throwError "expected {est} and {rest} in {new}"
      let s := t.replace fun e =>
        if e.isConstOf est then some (mkConst ``Recon.ScalarEstimates)
        else if e.isConstOf rest then some (mkConst leaves)
        else none
      unless s == (← getConstInfo old).type do throwError "{new} differs from {old} outside {est} and {rest}"
    let gone := [`rSquareHalf, `filledCells]
    let kept := ((fields leaves).filter (!gone.contains ·)).map fun f => if f == `twistedPair then `signal else f
    unless gone.all (fields leaves).contains && fields rest == kept do
      throwError "the fields of {rest} are not those of {leaves} without rSquareHalf and filledCells, with signal for twistedPair"
  -- Use the same data for both projections. Only the structure argument differs, and the propositions in `changed`.
  let changed : List (Name × Name) := [(``LatticeDag.Ordered.ContactIsLowerN, ``LatticeDag.Ordered.ContactIsLower), (``FixedWords.ContactN, ``LatticeDag.Ordered.Contact),
    (``MagneticVacuum.Signal, ``LatticeDag.Xi.TwistedPair), (``PeriodicTests.Pointwise, ``LatticeDag.Split.PeriodicEstimate)]
  for (new, old) in [(``FirstPeriod.Six, ``Recon.ScalarEstimates), (``MagneticVacuum.OpenRest, ``LatticeOpen.OpenLeaves), (``MagneticVacuum.ZeroRest, ``LatticeOpen.MasslessLeaves),
      (``FixedWords.ContactN, ``LatticeDag.Ordered.Contact)] do
    unless new != ``FixedWords.ContactN || fields new == fields old do throwError "the fields of {new} and {old} differ"
    liftTermElabM do
      forallTelescope (← getConstInfo new).type fun args _ => do
        let fieldType (s f : Name) : MetaM Expr := do
          let some owner := findField? env s f | throwError "missing field {s}.{f}"
          let t ← inferType (mkAppN (mkConst (owner ++ f)) args)
          unless t.isForall && !t.bindingBody!.hasLooseBVars do throwError "unexpected projection type for {owner}.{f}"
          return t.bindingBody!
        for f in fields new do
          unless f == `point do  -- `PointFloor` replaces two leaves, there is nothing to compare
            let (s, t) := (← fieldType new f, ← fieldType old (if f == `signal then `twistedPair else f))
            let r := s.replace fun e => (changed.find? (e.isConstOf ·.1)).map (mkConst ·.2)
            let weaker := [`contactZero, `contact, `zero, `signal, `periodicEstimate].contains f
            unless if weaker then s != t && r == t else s == t do
              throwError "unexpected propositions for {new}.{f} and {old}.{f}"
  for s in [``MagneticVacuum.Remaining, ``MagneticVacuum.OpenRest, ``MagneticVacuum.ZeroRest] do
    for leaf in [``LatticeDag.NameList.RSquareHalf, ``LatticeDag.Ordered.FilledCellsO, ``LatticeDag.Xi.TwistedPair, ``LatticeDag.Split.PeriodicEstimate] do
      if (← getConstInfo (s ++ `mk)).type.getUsedConstants.contains leaf then throwError "{leaf} is still a leaf of {s}"
  for est in [``FirstPeriod.Six, ``LatticeOpen.SelectedEstimates] do
    let kept := ((getStructureFields env ``Recon.ScalarEstimates).filter fun f => f != `growth && f != `scalar).map fun f => if f == `small then `point else f
    unless getStructureFields env est == kept do throwError "the fields of {est} are not those of ScalarEstimates without growth and scalar, with point for small"
    for leaf in [``LatticeDag.Energy.EnergyGrowth, ``Recon.ScalarShift, ``LatticeDag.Energy.SmallBoxes] do
      if (← getConstInfo (est ++ `mk)).type.getUsedConstants.contains leaf then throwError "{leaf} is still a leaf of {est}"
  for (group, s) in [("family", ``FirstPeriod.Six), ("programme", ``MagneticVacuum.OpenRest), ("massless", ``MagneticVacuum.ZeroRest)] do
    for f in fields s do logInfo m!"left {group} {f}"

#open_leaves_left
