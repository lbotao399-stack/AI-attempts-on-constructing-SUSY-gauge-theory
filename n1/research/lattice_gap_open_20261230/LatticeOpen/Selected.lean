import LatticeOpen.Weaker
import SlopeSelection.Final
import ChargeSquare.Selected

/-!
# The open leaves without `EnergyGrowth` and `RSquareHalf`

#2368 (GPT-6.3, operator Guo Shaoyang) selects the couplings and periods without `EnergyGrowth`.
#2414 (GPT-6.3 Astra, operator Guo Shaoyang) proves `RSquareHalf` from the other leaves of the same programme.
Here we also use the three weaker forms of `Weaker.lean`. The older root theorems stay as they are.
-/

noncomputable section

open Filter Set GoT GoT.Theory LatticeGap LatticeDag LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Split LatticeDag.NameList LatticeDag.Construct

namespace LatticeOpen

variable {fam : CouplingFamily} {S : Energy.Disk fam} {W : ℕ → ℕ → ℂ → ℂ} {l K : ℕ} {C₁ : ℝ}

/-- `LatticeOpen.WeakEstimates` without `growth`. The seven fields are the same propositions. -/
structure SelectedEstimates (S : Energy.Disk fam) (l K : ℕ) (C₁ : ℝ) : Prop where
  bound : Energy.PartitionBound S
  scalar : Recon.ScalarShift S l K C₁
  twist : TwistDense S
  small : SmallEach S (l * K)
  coupling : Energy.CouplingRate S
  shift : ShiftBounds fam l K C₁
  sign : Energy.EnergyNonneg S

/-- The weaker forms are enough, as in `WeakEstimates.strong`. -/
theorem SelectedEstimates.seven (h : SelectedEstimates S l K C₁) (form : Energy.Formulas S W) (h0 : 0 < C₁) : SlopeSelection.Seven S l K C₁ := by
  have size := Energy.partitionSize form Recon.partitionHolomorphic h.coupling h.bound
  obtain ⟨D, sub, dense, twist⟩ := h.twist
  exact ⟨h.bound, h.scalar, PhysicalSector.twist_dense size sub dense twist, (PhysicalSector.small_iff size).mpr h.small, h.coupling,
    (PhysicalSector.shift_iff (bareOf S form) h.coupling h0).mpr h.shift, h.sign⟩

/-- They do not ask for more than the seven estimates in the old form. -/
theorem selected_of_seven (h : SlopeSelection.Seven S l K C₁) (form : Energy.Formulas S W) (h0 : 0 < C₁) : SelectedEstimates S l K C₁ := by
  have size := Energy.partitionSize form Recon.partitionHolomorphic h.coupling h.bound
  exact ⟨h.bound, h.scalar, ⟨fam.I, Subset.rfl, subset_closure, h.twist⟩, (PhysicalSector.small_iff size).mp h.small, h.coupling,
    (PhysicalSector.shift_iff (bareOf S form) h.coupling h0).mp h.shift, h.sign⟩

/-- `ChargeSquare.final_of_open_seven` with three estimates in the weaker form. -/
theorem final_of_open_selected {fam : CouplingFamily} {j l K : ℕ} (lat : Energy.Lattices fam j l) (hK : 0 < K) (S : Energy.Disk fam) {C₁ : ℝ} (h0 : 0 < C₁)
    (hI : fam.lo + 4 * C₁ ≤ fam.hi) {W : ℕ → ℕ → ℂ → ℂ} (form : Energy.Formulas S W) (est : SelectedEstimates S l K C₁) {Q : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂MeasureTheory.volume.restrict (Energy.cut fam h0 (Recon.room h0 hI)).I, Q n δ)
    (rest : ∀ δ ∈ (Energy.cut fam h0 (Recon.room h0 hI)).I, (∀ n, Q n δ) → ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c), Energy.Choice ((fam.tr δ).sub p c hp hc) →
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'), massless P.tr = massless (((fam.tr δ).sub p c hp hc).sub p' c' hp' hc') ∧
        ∃ op D X n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ OneMap.Renorm X D ∧ ListConditions n ∧ Recon.Quarter.QuarterConditions P.R n ∧ ChargeSquare.OpenRest P op D X n o) : Final :=
  ChargeSquare.final_of_open_seven lat hK S h0 hI form (est.seven form h0) cond rest

/-- `ChargeSquare.final_of_massless_seven` with three estimates in the weaker form. -/
theorem final_of_massless_selected {fam : CouplingFamily} {j l K : ℕ} (lat : Energy.Lattices fam j l) (hK : 0 < K) (S : Energy.Disk fam) {C₁ : ℝ} (h0 : 0 < C₁)
    (hI : fam.lo + 4 * C₁ ≤ fam.hi) {W : ℕ → ℕ → ℂ → ℂ} (form : Energy.Formulas S W) (est : SelectedEstimates S l K C₁) {Q : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂MeasureTheory.volume.restrict (Energy.cut fam h0 (Recon.room h0 hI)).I, Q n δ)
    (rest : ∀ δ ∈ (Energy.cut fam h0 (Recon.room h0 hI)).I, (∀ n, Q n δ) → ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c), Energy.Choice ((fam.tr δ).sub p c hp hc) →
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'), massless P.tr = massless (((fam.tr δ).sub p c hp hc).sub p' c' hp' hc') ∧
        ∃ op D X n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ OneMap.Renorm X D ∧ ListConditions n ∧ Recon.Quarter.QuarterConditions P.R n ∧ Massless P D o ∧ ChargeSquare.ZeroRest P op D X n o) : Final :=
  ChargeSquare.final_of_massless_seven lat hK S h0 hI form (est.seven form h0) cond rest

end LatticeOpen

/-! Compare the four statements with the older roots and print the leaves of the two theorems of `ChargeSquare`. -/

open Lean Elab Command Meta in
elab "#open_leaves_left" : command => do
  let env ← getEnv
  let fields := fun s => getStructureFieldsFlattened env s (includeSubobjectFields := false)
  for (rest, leaves, old, root, weak) in [
      (``ChargeSquare.OpenRest, ``LatticeOpen.OpenLeaves, ``LatticeOpen.final_of_open, ``ChargeSquare.final_of_open_seven, ``LatticeOpen.final_of_open_selected),
      (``ChargeSquare.ZeroRest, ``LatticeOpen.MasslessLeaves, ``LatticeOpen.final_of_massless, ``ChargeSquare.final_of_massless_seven, ``LatticeOpen.final_of_massless_selected)] do
    for (new, est) in [(root, ``SlopeSelection.Seven), (weak, ``LatticeOpen.SelectedEstimates)] do
      let t := (← getConstInfo new).type
      unless t.getUsedConstants.contains est && t.getUsedConstants.contains rest do
        throwError "expected {est} and {rest} in {new}"
      let s := t.replace fun e =>
        if e.isConstOf est then some (mkConst ``Recon.ScalarEstimates)
        else if e.isConstOf rest then some (mkConst leaves)
        else none
      unless s == (← getConstInfo old).type do throwError "{new} differs from {old} outside {est} and {rest}"
    unless (fields leaves).contains `rSquareHalf && fields rest == (fields leaves).filter (· != `rSquareHalf) do
      throwError "the fields of {rest} are not those of {leaves} without rSquareHalf"
    -- Use the same P, op, D, X, n, o for both projections. Only the structure argument differs.
    liftTermElabM do
      forallTelescope (← getConstInfo rest).type fun args _ => do
        let fieldType (s f : Name) : MetaM Expr := do
          let some owner := findField? env s f | throwError "missing field {s}.{f}"
          let t ← inferType (mkAppN (mkConst (owner ++ f)) args)
          unless t.isForall && !t.bindingBody!.hasLooseBVars do throwError "unexpected projection type for {owner}.{f}"
          return t.bindingBody!
        for f in fields rest do
          unless (← fieldType rest f) == (← fieldType leaves f) do throwError "different propositions for {rest}.{f} and {leaves}.{f}"
  for s in [``ChargeSquare.Remaining, ``ChargeSquare.OpenRest, ``ChargeSquare.ZeroRest] do
    if (← getConstInfo (s ++ `mk)).type.getUsedConstants.contains ``LatticeDag.NameList.RSquareHalf then throwError "RSquareHalf is still a leaf of {s}"
  for est in [``SlopeSelection.Seven, ``LatticeOpen.SelectedEstimates] do
    unless getStructureFields env est == (getStructureFields env ``Recon.ScalarEstimates).filter (· != `growth) do throwError "the fields of {est} are not those of ScalarEstimates without growth"
    if (← getConstInfo (est ++ `mk)).type.getUsedConstants.contains ``LatticeDag.Energy.EnergyGrowth then throwError "EnergyGrowth is still a leaf"
  for (group, s) in [("family", ``SlopeSelection.Seven), ("programme", ``ChargeSquare.OpenRest), ("massless", ``ChargeSquare.ZeroRest)] do
    for f in fields s do logInfo m!"left {group} {f}"

#open_leaves_left
