import LatticeOpen.Massless
import PhysicalSector.Shift

/-!
# The same theorems with three leaves in a weaker form

Upstream's package `mass_gap_u19_physical_sector_20261230` [#2057] shows that three leaves about the family of couplings follow from forms that ask for less.
Here these forms are put into `final_of_open` and `final_of_massless`. **The number of open leaves is the same**: three leaves are exchanged for three weaker ones.
With the other leaves the weak forms are equivalent to the old ones (`weak_iff`), so a proof of either form can be used.
-/

noncomputable section

open Filter Set GoT GoT.Theory LatticeGap LatticeDag LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Split LatticeDag.NameList LatticeDag.Construct

namespace LatticeOpen

variable {fam : CouplingFamily}

/-- **Weaker form of `TwistBound`**: `Z_P ≤ Z_A` in the limit of zero spacing, only for the couplings of some dense subset of the interval. -/
def TwistDense (S : Energy.Disk fam) : Prop :=
  ∃ D ⊆ fam.I, fam.I ⊆ closure D ∧ ∀ i, ∀ x ∈ D, ∀ ε > 0, ∀ᶠ N in atTop,
    Real.exp (-S.w x i N) * Energy.ZP fam x i N ≤ Real.exp (-S.w x i N) * Energy.ZA fam x i N + ε

/-- **Weaker form of `SmallBoxes`**: in each of the first `k` boxes, at each coupling, `Z_P` is not small for all fine lattices.
The bound and the first cutoff may depend on the box and on the coupling. -/
def SmallEach (S : Energy.Disk fam) (k : ℕ) : Prop :=
  ∀ i < k, ∀ x ∈ fam.I, ∃ b > 0, ∀ᶠ N in atTop, b ≤ Real.exp (-S.w x i N) * Energy.ZP fam x i N

/-- **Weaker form of `CouplingShift`**: two inequalities between bare couplings, instead of a coupling `δ'` at which they are equal. -/
def ShiftBounds (fam : CouplingFamily) (l K : ℕ) (C₁ : ℝ) : Prop :=
  ∀ i N, ∀ x ∈ Icc (fam.lo + C₁) fam.hi,
    (fam.tr (x - C₁)).β i (N + K) ≤ (fam.tr x).β (i + l * K) N ∧ (fam.tr x).β (i + l * K) N ≤ (fam.tr x).β i (N + K)

/-- `Recon.ScalarEstimates` with `TwistDense`, `SmallEach` and `ShiftBounds` in place of `TwistBound`, `SmallBoxes` and `CouplingShift`.
The other five leaves are the same propositions. -/
structure WeakEstimates (S : Energy.Disk fam) (l K : ℕ) (C₁ : ℝ) : Prop where
  bound : Energy.PartitionBound S
  scalar : Recon.ScalarShift S l K C₁
  twist : TwistDense S
  small : SmallEach S (l * K)
  coupling : Energy.CouplingRate S
  shift : ShiftBounds fam l K C₁
  growth : Energy.EnergyGrowth S
  sign : Energy.EnergyNonneg S

variable {S : Energy.Disk fam} {W : ℕ → ℕ → ℂ → ℂ} {l K : ℕ} {C₁ : ℝ}

/-- The data of `S` and `W` in the form of upstream's package. -/
def bareOf (S : Energy.Disk fam) (form : Energy.Formulas S W) : PhysicalSector.Bare fam where
  R := S.R
  pos := S.pos
  lo := S.lo
  hi := S.hi
  W := W
  b := S.b
  real i N x hx := by rw [form.W_eq i N x hx, Complex.ofReal_im]
  hol := form.W_hol
  bare := S.b_eq

/-- **The three weaker forms are enough** [#2057: `small_iff`, `twist_dense`, `shift_iff`], because of `PartitionBound` and `CouplingRate`. -/
theorem WeakEstimates.strong (h : WeakEstimates S l K C₁) (form : Energy.Formulas S W) (h0 : 0 < C₁) : Recon.ScalarEstimates S l K C₁ := by
  have size := Energy.partitionSize form Recon.partitionHolomorphic h.coupling h.bound
  obtain ⟨D, sub, dense, twist⟩ := h.twist
  exact ⟨h.bound, h.scalar, PhysicalSector.twist_dense size sub dense twist, (PhysicalSector.small_iff size).mpr h.small, h.coupling,
    (PhysicalSector.shift_iff (bareOf S form) h.coupling h0).mpr h.shift, h.growth, h.sign⟩

/-- They do not ask for more than the leaves of `final_of_open`. -/
theorem weak_of_strong (h : Recon.ScalarEstimates S l K C₁) (form : Energy.Formulas S W) (h0 : 0 < C₁) : WeakEstimates S l K C₁ := by
  have size := Energy.partitionSize form Recon.partitionHolomorphic h.coupling h.bound
  exact ⟨h.bound, h.scalar, ⟨fam.I, Subset.rfl, subset_closure, h.twist⟩, (PhysicalSector.small_iff size).mp h.small, h.coupling,
    (PhysicalSector.shift_iff (bareOf S form) h.coupling h0).mp h.shift, h.growth, h.sign⟩

theorem weak_iff (form : Energy.Formulas S W) (h0 : 0 < C₁) : WeakEstimates S l K C₁ ↔ Recon.ScalarEstimates S l K C₁ :=
  ⟨fun h => h.strong form h0, fun h => weak_of_strong h form h0⟩

/-- **`final_of_open` with the three weaker forms.** The number of open leaves is the same, 31; only `est` is different. -/
theorem final_of_open_weak {fam : CouplingFamily} {j l K : ℕ} (lat : Energy.Lattices fam j l) (hK : 0 < K) (S : Energy.Disk fam) {C₁ : ℝ} (h0 : 0 < C₁)
    (hI : fam.lo + 4 * C₁ ≤ fam.hi) {W : ℕ → ℕ → ℂ → ℂ} (form : Energy.Formulas S W) (est : WeakEstimates S l K C₁) {Q : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂MeasureTheory.volume.restrict (Energy.cut fam h0 (Recon.room h0 hI)).I, Q n δ)
    (rest : ∀ δ ∈ (Energy.cut fam h0 (Recon.room h0 hI)).I, (∀ n, Q n δ) → ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c), Energy.Choice ((fam.tr δ).sub p c hp hc) →
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'), massless P.tr = massless (((fam.tr δ).sub p c hp hc).sub p' c' hp' hc') ∧
        ∃ op D X n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ OneMap.Renorm X D ∧ ListConditions n ∧ Recon.Quarter.QuarterConditions P.R n ∧ OpenLeaves P op D X n o) : Final :=
  final_of_open lat hK S h0 hI form (est.strong form h0) cond rest

/-- **`final_of_massless` with the three weaker forms.** The number of open leaves is the same, 30; only `est` is different. -/
theorem final_of_massless_weak {fam : CouplingFamily} {j l K : ℕ} (lat : Energy.Lattices fam j l) (hK : 0 < K) (S : Energy.Disk fam) {C₁ : ℝ} (h0 : 0 < C₁)
    (hI : fam.lo + 4 * C₁ ≤ fam.hi) {W : ℕ → ℕ → ℂ → ℂ} (form : Energy.Formulas S W) (est : WeakEstimates S l K C₁) {Q : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂MeasureTheory.volume.restrict (Energy.cut fam h0 (Recon.room h0 hI)).I, Q n δ)
    (rest : ∀ δ ∈ (Energy.cut fam h0 (Recon.room h0 hI)).I, (∀ n, Q n δ) → ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c), Energy.Choice ((fam.tr δ).sub p c hp hc) →
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'), massless P.tr = massless (((fam.tr δ).sub p c hp hc).sub p' c' hp' hc') ∧
        ∃ op D X n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ OneMap.Renorm X D ∧ ListConditions n ∧ Recon.Quarter.QuarterConditions P.R n ∧ Massless P D o ∧ MasslessLeaves P op D X n o) : Final :=
  final_of_massless lat hK S h0 hI form (est.strong form h0) cond rest

end LatticeOpen

/-! Checked at compile time: with `ScalarEstimates` in place of `WeakEstimates` the two statements are those of `final_of_open` and `final_of_massless`,
both structures have the same eight fields, and the three old forms do not occur in the weak one. -/

open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  for (weak, old) in [(``LatticeOpen.final_of_open_weak, ``LatticeOpen.final_of_open), (``LatticeOpen.final_of_massless_weak, ``LatticeOpen.final_of_massless)] do
    let t := (← getConstInfo weak).type
    unless t.getUsedConstants.contains ``LatticeOpen.WeakEstimates do throwError "{weak} does not use the weak forms"
    let s := t.replace fun e => if e.isConstOf ``LatticeOpen.WeakEstimates then some (mkConst ``Recon.ScalarEstimates) else none
    unless s == (← getConstInfo old).type do throwError "{weak} differs from {old} in more than the estimates"
  unless getStructureFields env ``LatticeOpen.WeakEstimates == getStructureFields env ``Recon.ScalarEstimates do throwError "the fields are not the same"
  for c in (← getConstInfo ``LatticeOpen.WeakEstimates.mk).type.getUsedConstants do
    if [``LatticeDag.Energy.TwistBound, ``LatticeDag.Energy.SmallBoxes, ``LatticeDag.Energy.CouplingShift].contains c then throwError "{c} is still a leaf"
