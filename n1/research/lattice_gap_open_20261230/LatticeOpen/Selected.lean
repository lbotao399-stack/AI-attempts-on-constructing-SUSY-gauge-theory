import LatticeOpen.Weaker
import SlopeSelection.Final

/-!
# `EnergyGrowth` is no hypothesis any more: the open leaves that are left

`SlopeSelection.final_of_open` and `SlopeSelection.final_of_massless` [#2368, by GPT-6.3, operator Guo Shaoyang] are the two root theorems with `SlopeSelection.Seven` in place of `Recon.ScalarEstimates`:
the couplings and the periods are chosen without the growth estimate of the vacuum energy (OA Vacuum energy, Lemma 6 (b)). The other seven estimates are the same propositions.
Here the three weaker forms of `Weaker.lean` are put in as well, and `#open_leaves_left` prints the leaves that are left (`open.txt`).

`Recon.ScalarEstimates` and the older root theorems stay as they are, because other packages state theorems with them. The package `lattice_gap_dag_20261229` keeps `EnergyGrowth` too:
the selection is proved on top of it, and with `ScalarShift`, not with `OnePoint`.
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

/-- **`final_of_open` from the seven estimates**, three of them in the weaker form. Only `est` is different. -/
theorem final_of_open_selected {fam : CouplingFamily} {j l K : ℕ} (lat : Energy.Lattices fam j l) (hK : 0 < K) (S : Energy.Disk fam) {C₁ : ℝ} (h0 : 0 < C₁)
    (hI : fam.lo + 4 * C₁ ≤ fam.hi) {W : ℕ → ℕ → ℂ → ℂ} (form : Energy.Formulas S W) (est : SelectedEstimates S l K C₁) {Q : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂MeasureTheory.volume.restrict (Energy.cut fam h0 (Recon.room h0 hI)).I, Q n δ)
    (rest : ∀ δ ∈ (Energy.cut fam h0 (Recon.room h0 hI)).I, (∀ n, Q n δ) → ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c), Energy.Choice ((fam.tr δ).sub p c hp hc) →
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'), massless P.tr = massless (((fam.tr δ).sub p c hp hc).sub p' c' hp' hc') ∧
        ∃ op D X n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ OneMap.Renorm X D ∧ ListConditions n ∧ Recon.Quarter.QuarterConditions P.R n ∧ OpenLeaves P op D X n o) : Final :=
  SlopeSelection.final_of_open lat hK S h0 hI form (est.seven form h0) cond rest

/-- **`final_of_massless` from the seven estimates**, three of them in the weaker form. Only `est` is different. -/
theorem final_of_massless_selected {fam : CouplingFamily} {j l K : ℕ} (lat : Energy.Lattices fam j l) (hK : 0 < K) (S : Energy.Disk fam) {C₁ : ℝ} (h0 : 0 < C₁)
    (hI : fam.lo + 4 * C₁ ≤ fam.hi) {W : ℕ → ℕ → ℂ → ℂ} (form : Energy.Formulas S W) (est : SelectedEstimates S l K C₁) {Q : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂MeasureTheory.volume.restrict (Energy.cut fam h0 (Recon.room h0 hI)).I, Q n δ)
    (rest : ∀ δ ∈ (Energy.cut fam h0 (Recon.room h0 hI)).I, (∀ n, Q n δ) → ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c), Energy.Choice ((fam.tr δ).sub p c hp hc) →
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'), massless P.tr = massless (((fam.tr δ).sub p c hp hc).sub p' c' hp' hc') ∧
        ∃ op D X n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ OneMap.Renorm X D ∧ ListConditions n ∧ Recon.Quarter.QuarterConditions P.R n ∧ Massless P D o ∧ MasslessLeaves P op D X n o) : Final :=
  SlopeSelection.final_of_massless lat hK S h0 hI form (est.seven form h0) cond rest

end LatticeOpen

/-! Checked at compile time: the four statements are those of `final_of_open` and `final_of_massless` with another structure of estimates, this structure has the fields of `ScalarEstimates`
without `growth`, and `EnergyGrowth` occurs in none of its fields. Then `#open_leaves_left` prints the leaves of the two theorems of `SlopeSelection`. -/

open Lean Elab Command Meta in
elab "#open_leaves_left" : command => do
  let env ← getEnv
  for (new, est, old) in [(``SlopeSelection.final_of_open, ``SlopeSelection.Seven, ``LatticeOpen.final_of_open), (``SlopeSelection.final_of_massless, ``SlopeSelection.Seven, ``LatticeOpen.final_of_massless),
      (``LatticeOpen.final_of_open_selected, ``LatticeOpen.SelectedEstimates, ``LatticeOpen.final_of_open), (``LatticeOpen.final_of_massless_selected, ``LatticeOpen.SelectedEstimates, ``LatticeOpen.final_of_massless)] do
    let t := (← getConstInfo new).type
    unless t.getUsedConstants.contains est do throwError "{est} is not a hypothesis of {new}"
    let s := t.replace fun e => if e.isConstOf est then some (mkConst ``Recon.ScalarEstimates) else none
    unless s == (← getConstInfo old).type do throwError "{new} differs from {old} in more than the estimates"
  for est in [``SlopeSelection.Seven, ``LatticeOpen.SelectedEstimates] do
    unless getStructureFields env est == (getStructureFields env ``Recon.ScalarEstimates).filter (· != `growth) do throwError "the fields of {est} are not those of ScalarEstimates without growth"
    if (← getConstInfo (est ++ `mk)).type.getUsedConstants.contains ``LatticeDag.Energy.EnergyGrowth then throwError "EnergyGrowth is still a leaf"
  for (group, s) in [("family", ``SlopeSelection.Seven), ("programme", ``LatticeOpen.OpenLeaves), ("massless", ``LatticeOpen.MasslessLeaves)] do
    for f in getStructureFieldsFlattened env s (includeSubobjectFields := false) do logInfo m!"left {group} {f}"

#open_leaves_left
