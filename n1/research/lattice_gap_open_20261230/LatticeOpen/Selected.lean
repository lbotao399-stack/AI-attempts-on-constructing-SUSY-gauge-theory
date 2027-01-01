import LatticeOpen.Weaker
import RealSlopes.Final
import VacuumShare.Final
import SparseRunning.Final
import SparseRunning.Previous
import ChargedWave.Final
import TraceSpin.Final
import AxialCurrent.Final
import FrameRotations.Final
import LatticeCharacter.Final
import IndexRoot.Final
import NativeStages.Open
import NativeStages.OpenAverage
import NativeStages.Massless
import NativeStages.MasslessAverage
import NativeStages.Other
import NativeStages.Restrict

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
#2558 (GPT-6.3 Astra, operator Guo Shaoyang) needs only the real slopes of the bare coupling (`CouplingFamily.rate`). The leaf `CouplingRate` and the data
`Energy.Formulas` are not asked for any more, and `PartitionSize` stands in place of `PartitionBound`: it also says that both partition functions are holomorphic.
#2591 (GPT-6.3 Astra, operator Guo Shaoyang) asks for `TrialShift.Narrow` in place of `CouplingShift`: only for late periods and fine cutoffs, and only on the upper strip of the window.
#2620 (GPT-6.3 Astra, operator Guo Shaoyang) gives the roots `VacuumShare.final_of_…_share`, with the five estimates `VacuumShare.ShareFive`: `Visible` in place of `TwistBound`,
`LateFloor` in place of `PointFloor`, `WeightedSign` in place of `EnergyNonneg`, `Narrow` and `PartitionSize`.
#2651 (GPT-6.3 Astra, operator Guo Shaoyang) asks for `PressureRatio.PressureFive` in place of `ShareFive`: there are weights `0 < u i ≤ 1`, with `log (1 / u i)` small compared with the volume, such that
`PressureRatio.Comparison` stands in place of `Visible` and `PressureRatio.AtScaleSign` in place of `WeightedSign`. Both use the SAME weights. The weights `u i = 1` give the older estimates.
#2673 (GPT-6.3 Astra, operator Guo Shaoyang) gives the roots `SparseRunning.final_of_…_sparse`. They use `PressureFive`, and `SparseRunning.NativePair` (one time-ordered pair of tests on a grid
of scales) in place of `RunningWitness`.
#2691 (GPT-6.3 Astra, operator Guo Shaoyang) gives the roots `ChargedWave.final_of_…_wave`, with `ChargedWave.Pair` in place of `NativePair`: the two labels may be any two combinations of `φ` and `φ̄`,
for example `φ + φ̄` in both slots (`ChargedWave.from_pair` puts `φ`, `φ̄`). A proof of `Pair` must not use a nonzero anomaly coefficient or the exclusion of a zero trace, which are derived from it, and
`ShortDistanceFrame` must not be proved from the result. `MarkedProduct.Original` (#2696) is a stronger, sufficient input for `Pair` and no leaf here.
#2718 and #2732 (GPT-6.3 Astra, operator Guo Shaoyang) give the roots `TraceSpin.final_of_…_triple`, with `TraceSpin.ThreeMultiplet` in place of `HalfMultiplet`: three local equations, for `δ̄ φ`, `δ R`
and `δ̄ J`. The equation for the trace (`TraceSpin.restore`) and the laws of the scalar and of the vector (`MassScalar.restore`) are theorems. A proof of the three equations must not use these results, the mixed
algebra or the charge square, and `LatticeRotations`, `ShortDistanceFrame`, `SectorFreeLimit`, `StressWard` must be proved without the two laws and the equation for the trace.
#2746 (GPT-6.3 Astra, operator Guo Shaoyang) gives the roots `AxialCurrent.final_of_…_dotted`, with `AxialCurrent.TwoMultiplet` in place of `ThreeMultiplet`: the level of `J` (`LowJ`) and two local equations, for
`δ̄ φ` and `δ̄ J`. `ThreeMultiplet` implies it when the names have the dimensions that the lists ask for (`AxialCurrent.from_triple`). The equation for `δ R` (`AxialCurrent.restore`) is a theorem, which uses `Pair` for the
nonvanishing. A proof of `Pair`, `ShortDistanceFrame`, `StressWard`, `LatticeRotations` or the two equations must not use that theorem.

#2758 and #2771 (GPT-6.3 Astra, operator Guo Shaoyang) give the roots `FrameRotations.final_of_…_staged`, with two exchanged leaves. `ChiralAlignment.Input` stands in place of `TwoMultiplet`: it keeps
`LowJ` and the equation for `δ̄ J`, and replaces the equation for `δ̄ φ` by a test of the flux with fixed probes (`Calibrated`). That equation is then a theorem (`ChiralAlignment.supply`). `FrameRotations.Staged` stands in place of
`ShortDistanceFrame` and implies it together with `Available` (`FrameRotations.restore_frame`). Its first part compares rotations and speaks of no charge, its second part may assume `Available`, which contains `Q₀² = 0`.
A proof of the first part must not use `Q₀² = 0`. A proof of the second part may use of the charges exactly `Available`. No proof of a part of `Staged`, of `Calibrated`, `Pair`, `StressWard` or `LatticeRotations` may use the
equations for `δ̄ φ`, `δ R` or the trace, or the laws of the scalar and the vector.

#2780 (GPT-6.3 Astra, operator Guo Shaoyang) gives the roots `LatticeCharacter.final_of_…_character`, with `LatticeCharacter.ChargeTwo` in place of `LatticeCharge`: the ordered lattice words at mass 0 that change sign under
one given quarter turn (`lQuarter`) tend to zero. The old leaf asked for some character of each limit theory. `ChargeTwo` asks for this one, which is then the charge of every limit theory (`LatticeCharacter.charge_at`). A proof of
`ChargeTwo` must not use `charge_at`, `LatticeCharacter.previous` or anything that is derived from the character, such as the neutrality of the exact terms, the ring relation or the gap.
The index theorem removes the leaf `ChargeTwo`. The index of the adjoint overlap operator is divisible by four on every link field in the support of the plaquette cutoff
(`LatticeLinks.four`, #2815; the transport of the index, the comparison of two lattices and the refinement of the links by GPT-6.3 Astra, operator Guo Shaoyang, the four copies in `overlap_index_four_copies_20270101`).
So the ordered words vanish exactly on each lattice, once their fields turn exactly. The roots `IndexRoot.final_of_…_index` ask for a weaker form of this in `turn : NullTwist.exteriorTest o.R0 D.G` (#2820): for each
name by itself and each fourth root of unity, from some period and then from some spacing on, the quarter turn of the gluino letters (`lQuarter`, not a turn of the lattice axes) multiplies the lattice field of the part
of the name with this charge by the same root, up to an error whose value in the exterior algebra of the letters is zero on every link field. This is a condition on the choice of the fields, not one of the open leaves, and it is not proved: `ConditionsLeft.lean` lists it.
#2844 (GPT-6.3 Astra, operator Guo Shaoyang) gives the present roots `NativeStages.final_of_…_stages`. They ask for reflection positivity and for the contact estimate at each bound on the weight of the labels from some period on, which may
depend on this bound and on nothing else (`NativeWindow.PositiveAt`, `zeroAt`, `massiveAt`). `ReflectionPositiveO`, `ContactIsLowerN` and `ContactN` asked for one period for all labels. At mass 0 the two estimates together are the
test `NativeWindow.ZeroTests`; with a small mass they are `NativeWindow.BoundedTests` (`NativeStages.zero_inputs`, `open_inputs`). We still count them as two estimates. They ask for less (`NativeStages.restrict_zero`, `restrict_open`), and neither is proved.
The number of derivatives in the contact estimate must not depend on the period. A proof of `ZeroTests` or `BoundedTests` must not use anything that is derived from the list of leaves.
Here we also use two weaker forms of `Weaker.lean`. They belong to the roots of #2558 and are sufficient conditions for the present estimates (`SelectedEstimates.pressure`). The older root theorems stay as they are.
-/

noncomputable section

open Filter Set GoT GoT.Theory LatticeGap LatticeDag LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Split LatticeDag.NameList LatticeDag.Construct

namespace LatticeOpen

variable {fam : CouplingFamily} {S : Energy.Disk fam} {l K : ℕ} {C₁ : ℝ}

/-- The bare coupling is continuous on the real window, by the real secant bounds of `CouplingFamily.rate`: the lower one gives monotonicity, the upper one the Lipschitz constant. -/
theorem bare_continuousOn (fam : CouplingFamily) (i N : ℕ) : ContinuousOn (fun x => (fam.tr x).β i N) fam.I := by
  obtain ⟨c, hc, D, h⟩ := fam.rate
  have le : ∀ x ∈ fam.I, ∀ y ∈ fam.I, x ≤ y → |(fam.tr x).β i N - (fam.tr y).β i N| ≤ |D| * |x - y| := by
    intro x hx y hy hxy
    have bounds := h i N x hx y hy hxy
    have low : 0 ≤ (fam.tr y).β i N - (fam.tr x).β i N := (mul_nonneg hc.le (sub_nonneg.mpr hxy)).trans bounds.1
    rw [abs_sub_comm, abs_of_nonneg low, abs_sub_comm x, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact bounds.2.trans (mul_le_mul_of_nonneg_right (le_abs_self D) (sub_nonneg.mpr hxy))
  refine (LipschitzOnWith.of_dist_le_mul (K := ⟨|D|, abs_nonneg D⟩) fun x hx y hy => ?_).continuousOn
  rw [Real.dist_eq, Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · exact le x hx y hy hxy
  · rw [abs_sub_comm, abs_sub_comm x]
    exact le y hy x hx hyx

/-- `PhysicalSector.shift_iff` (#2057) without `CouplingRate` and without an extension of the bare coupling to the disk. -/
theorem shift_iff_bounds (h0 : 0 < C₁) : Energy.CouplingShift fam l K C₁ ↔ ShiftBounds fam l K C₁ := by
  have sub (x : ℝ) (hx : x ∈ Icc (fam.lo + C₁) fam.hi) : Icc (x - C₁) x ⊆ fam.I := Icc_subset_Icc (by linarith [hx.1]) hx.2
  constructor
  · intro shift i N x hx
    obtain ⟨y, hy, e⟩ := shift i N x hx
    have mono := (PhysicalSector.bare_strict fam i (N + K)).monotoneOn
    have left : x - C₁ ∈ Icc (x - C₁) x := left_mem_Icc.mpr (sub_le_self x h0.le)
    have right : x ∈ Icc (x - C₁) x := right_mem_Icc.mpr (sub_le_self x h0.le)
    rw [e]
    exact ⟨mono (sub x hx left) (sub x hx hy) hy.1, mono (sub x hx hy) (sub x hx right) hy.2⟩
  · intro h i N x hx
    obtain ⟨y, hy, e⟩ := intermediate_value_Icc (sub_le_self x h0.le) ((bare_continuousOn fam i (N + K)).mono (sub x hx)) (h i N x hx)
    exact ⟨y, hy, e.symm⟩

/-- `RealSlopes.Five` with two estimates in the weaker form of `Weaker.lean`. -/
structure SelectedEstimates (S : Energy.Disk fam) (l K : ℕ) (C₁ : ℝ) : Prop where
  size : Energy.PartitionSize S
  twist : TwistDense S
  point : FirstPeriod.PointFloor S (l * K)
  shift : ShiftBounds fam l K C₁
  sign : Energy.EnergyNonneg S

/-- The weaker forms are enough. -/
theorem SelectedEstimates.five (h : SelectedEstimates S l K C₁) (h0 : 0 < C₁) : RealSlopes.Five S l K C₁ := by
  obtain ⟨D, sub, dense, twist⟩ := h.twist
  exact ⟨h.size, PhysicalSector.twist_dense h.size sub dense twist, h.point, (shift_iff_bounds h0).mpr h.shift, h.sign⟩

/-- They do not ask for more than the five estimates. -/
theorem selected_of_five (h : RealSlopes.Five S l K C₁) (h0 : 0 < C₁) : SelectedEstimates S l K C₁ :=
  ⟨h.size, ⟨fam.I, Subset.rfl, subset_closure, h.twist⟩, h.point, (shift_iff_bounds h0).mp h.shift, h.sign⟩

/-- The five older estimates, two of them in the weaker form, are sufficient for the present ones. -/
theorem SelectedEstimates.share {j : ℕ} (h : SelectedEstimates S l K C₁) (lat : Energy.Lattices fam j l) (hK : 0 < K) (h0 : 0 < C₁) (hI : fam.lo + 4 * C₁ ≤ fam.hi) :
    VacuumShare.ShareFive S l K C₁ :=
  VacuumShare.of_localfive lat hK h0 hI (TrialShift.of_five hI (h.five h0))

/-- The same for the present estimates of #2651, with the weights `u i = 1`. -/
theorem SelectedEstimates.pressure {j : ℕ} (h : SelectedEstimates S l K C₁) (lat : Energy.Lattices fam j l) (hK : 0 < K) (h0 : 0 < C₁) (hI : fam.lo + 4 * C₁ ≤ fam.hi) :
    PressureRatio.PressureFive S l K C₁ :=
  PressureRatio.of_share (h.share lat hK h0 hI)

/-- `RealSlopes.final_of_open_five` with two estimates in the weaker form. -/
theorem final_of_open_selected {fam : CouplingFamily} {j l K : ℕ} (lat : Energy.Lattices fam j l) (hK : 0 < K) (S : Energy.Disk fam) {C₁ : ℝ} (h0 : 0 < C₁)
    (hI : fam.lo + 4 * C₁ ≤ fam.hi) (est : SelectedEstimates S l K C₁) {Q : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂MeasureTheory.volume.restrict (Energy.cut fam h0 (Recon.room h0 hI)).I, Q n δ)
    (rest : ∀ δ ∈ (Energy.cut fam h0 (Recon.room h0 hI)).I, (∀ n, Q n δ) → ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c), Energy.Choice ((fam.tr δ).sub p c hp hc) →
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'), massless P.tr = massless (((fam.tr δ).sub p c hp hc).sub p' c' hp' hc') ∧
        ∃ op D X n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ OneMap.Renorm X D ∧ ListConditions n ∧ Recon.Quarter.QuarterConditions P.R n ∧ MagneticVacuum.OpenRest P op D X n o) : Final :=
  RealSlopes.final_of_open_five lat hK S h0 hI (est.five h0) cond rest

/-- `RealSlopes.final_of_massless_five` with two estimates in the weaker form. -/
theorem final_of_massless_selected {fam : CouplingFamily} {j l K : ℕ} (lat : Energy.Lattices fam j l) (hK : 0 < K) (S : Energy.Disk fam) {C₁ : ℝ} (h0 : 0 < C₁)
    (hI : fam.lo + 4 * C₁ ≤ fam.hi) (est : SelectedEstimates S l K C₁) {Q : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂MeasureTheory.volume.restrict (Energy.cut fam h0 (Recon.room h0 hI)).I, Q n δ)
    (rest : ∀ δ ∈ (Energy.cut fam h0 (Recon.room h0 hI)).I, (∀ n, Q n δ) → ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c), Energy.Choice ((fam.tr δ).sub p c hp hc) →
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'), massless P.tr = massless (((fam.tr δ).sub p c hp hc).sub p' c' hp' hc') ∧
        ∃ op D X n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ OneMap.Renorm X D ∧ ListConditions n ∧ Recon.Quarter.QuarterConditions P.R n ∧ Massless P D o ∧ MagneticVacuum.ZeroRest P op D X n o) : Final :=
  RealSlopes.final_of_massless_five lat hK S h0 hI (est.five h0) cond rest

end LatticeOpen

/-! Compare the statements of `RealSlopes` and those above with the older roots, which also ask for `W` and `form : Energy.Formulas S W`. Then compare the four roots of `VacuumShare`
with the roots of `RealSlopes`: only the five estimates differ. Then compare the four roots of `SparseRunning` with the roots of `VacuumShare`: only the estimates about the family and
the running of the coupling differ. Then compare the four roots of `ChargedWave` with the roots of `SparseRunning`: only the running of the coupling differs.
Then compare the four roots of `TraceSpin` with the roots of `ChargedWave`: only the equations of the multiplet differ.
Then compare the four roots of `AxialCurrent` with the roots of `TraceSpin`, the four roots of `FrameRotations` with the roots of `AxialCurrent`,
the four roots of `LatticeCharacter` with the roots of `FrameRotations`, the four roots of `IndexRoot` with the roots of `LatticeCharacter`,
and the four present roots, those of `NativeStages`, with the roots of `IndexRoot`, in the same way. Print the leaves of the present roots. -/

open Lean Elab Command Meta in
elab "#open_leaves_left" : command => do
  let env ← getEnv
  let fields := fun s => getStructureFieldsFlattened env s (includeSubobjectFields := false)
  -- the statement of an older root without the two hypotheses `W` and `form`
  let without (old : Name) := liftTermElabM do
    forallTelescope (← getConstInfo old).type fun args t => do
      let names ← args.mapM (·.fvarId!.getUserName)
      let some i := names.idxOf? `form | throwError "no hypothesis form in {old}"
      let kept := (args.toList.zipIdx.filter fun (_, k) => k + 1 != i && k != i).toArray.map (·.1)
      unless names[i - 1]! == `W && (← inferType args[i]!).getAppFn.isConstOf ``LatticeDag.Energy.Formulas do throwError "unexpected hypotheses in {old}"
      let s ← mkForallFVars kept t
      if s.hasFVar then throwError "W or form is used elsewhere in {old}"
      return s
  for (rest, leaves, old, root, weak) in [
      (``MagneticVacuum.OpenRest, ``LatticeOpen.OpenLeaves, ``LatticeOpen.final_of_open, ``RealSlopes.final_of_open_five, ``LatticeOpen.final_of_open_selected),
      (``MagneticVacuum.ZeroRest, ``LatticeOpen.MasslessLeaves, ``LatticeOpen.final_of_massless, ``RealSlopes.final_of_massless_five, ``LatticeOpen.final_of_massless_selected)] do
    for (new, est) in [(root, ``RealSlopes.Five), (weak, ``LatticeOpen.SelectedEstimates)] do
      let t := (← getConstInfo new).type
      unless t.getUsedConstants.contains est && t.getUsedConstants.contains rest do
        throwError "expected {est} and {rest} in {new}"
      let s := t.replace fun e =>
        if e.isConstOf est then some (mkConst ``Recon.ScalarEstimates)
        else if e.isConstOf rest then some (mkConst leaves)
        else none
      unless s == (← without old) do throwError "{new} differs from {old} outside {est}, {rest} and the formulas"
    let gone := [`rSquareHalf, `filledCells]
    let kept := ((fields leaves).filter (!gone.contains ·)).map fun f => if f == `twistedPair then `signal else f
    unless gone.all (fields leaves).contains && fields rest == kept do
      throwError "the fields of {rest} are not those of {leaves} without rSquareHalf and filledCells, with signal for twistedPair"
  -- Use the same data for both projections. Only the structure argument differs, and the propositions in `changed`.
  let changed : List (Name × Name) := [(``LatticeDag.Ordered.ContactIsLowerN, ``LatticeDag.Ordered.ContactIsLower), (``FixedWords.ContactN, ``LatticeDag.Ordered.Contact),
    (``MagneticVacuum.Signal, ``LatticeDag.Xi.TwistedPair), (``PeriodicTests.Pointwise, ``LatticeDag.Split.PeriodicEstimate)]
  for (new, old) in [(``RealSlopes.Five, ``Recon.ScalarEstimates), (``MagneticVacuum.OpenRest, ``LatticeOpen.OpenLeaves), (``MagneticVacuum.ZeroRest, ``LatticeOpen.MasslessLeaves),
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
          unless f == `point || f == `size do  -- `PointFloor` replaces two leaves, `PartitionSize` two leaves and `Formulas`: there is nothing to compare
            let (s, t) := (← fieldType new f, ← fieldType old (if f == `signal then `twistedPair else f))
            let r := s.replace fun e => (changed.find? (e.isConstOf ·.1)).map (mkConst ·.2)
            let weaker := [`contactZero, `contact, `zero, `signal, `periodicEstimate].contains f
            unless if weaker then s != t && r == t else s == t do
              throwError "unexpected propositions for {new}.{f} and {old}.{f}"
  for s in [``MagneticVacuum.Remaining, ``MagneticVacuum.OpenRest, ``MagneticVacuum.ZeroRest] do
    for leaf in [``LatticeDag.NameList.RSquareHalf, ``LatticeDag.Ordered.FilledCellsO, ``LatticeDag.Xi.TwistedPair, ``LatticeDag.Split.PeriodicEstimate] do
      if (← getConstInfo (s ++ `mk)).type.getUsedConstants.contains leaf then throwError "{leaf} is still a leaf of {s}"
  for est in [``RealSlopes.Five, ``LatticeOpen.SelectedEstimates] do
    let kept := ((getStructureFields env ``Recon.ScalarEstimates).filter (fun f => !([`growth, `scalar, `coupling].contains f))).map fun f => if f == `small then `point else if f == `bound then `size else f
    unless getStructureFields env est == kept do
      throwError "the fields of {est} are not those of ScalarEstimates without growth, scalar and coupling, with point for small and size for bound"
    let used := (← getConstInfo (est ++ `mk)).type.getUsedConstants
    unless used.contains ``LatticeDag.Energy.PartitionSize do throwError "PartitionSize is no leaf of {est}"
    for leaf in [``LatticeDag.Energy.EnergyGrowth, ``Recon.ScalarShift, ``LatticeDag.Energy.SmallBoxes, ``LatticeDag.Energy.CouplingRate, ``LatticeDag.Energy.PartitionBound, ``LatticeDag.Energy.Formulas] do
      if used.contains leaf then throwError "{leaf} is still a leaf of {est}"
  -- the roots of `VacuumShare` are those of `RealSlopes` with other estimates about the family, and nothing else differs
  for (new, old) in [(``VacuumShare.final_of_open_share, ``RealSlopes.final_of_open_five), (``VacuumShare.final_of_massless_share, ``RealSlopes.final_of_massless_five),
      (``VacuumShare.final_of_open_averaged_share, ``RealSlopes.final_of_open_averaged_five), (``VacuumShare.final_of_massless_averaged_share, ``RealSlopes.final_of_massless_averaged_five)] do
    let t := (← getConstInfo new).type
    unless t.getUsedConstants.contains ``VacuumShare.ShareFive do throwError "expected ShareFive in {new}"
    let s := t.replace fun e => if e.isConstOf ``VacuumShare.ShareFive then some (mkConst ``RealSlopes.Five) else none
    unless s == (← getConstInfo old).type do throwError "{new} differs from {old} outside the five estimates"
  let share := (← getConstInfo ``VacuumShare.ShareFive.mk).type.getUsedConstants
  for (f, leaf) in [(`size, ``LatticeDag.Energy.PartitionSize), (`visible, ``VacuumShare.Visible), (`floor, ``VacuumShare.LateFloor), (`shift, ``TrialShift.Narrow), (`sign, ``VacuumShare.WeightedSign)] do
    unless (getStructureFields env ``VacuumShare.ShareFive).contains f && share.contains leaf do throwError "{leaf} is no leaf of ShareFive"
  unless (getStructureFields env ``VacuumShare.ShareFive).size == 5 do throwError "ShareFive has another number of fields"
  -- the roots of `SparseRunning` are those of `VacuumShare` with `PressureFive`, and `ProbeOpen` or `ProbeZero`, and nothing else differs
  for (new, old, rest, before) in [
      (``SparseRunning.final_of_open_sparse, ``VacuumShare.final_of_open_share, ``SparseRunning.ProbeOpen, ``MagneticVacuum.OpenRest),
      (``SparseRunning.final_of_massless_sparse, ``VacuumShare.final_of_massless_share, ``SparseRunning.ProbeZero, ``MagneticVacuum.ZeroRest),
      (``SparseRunning.final_of_open_averaged_sparse, ``VacuumShare.final_of_open_averaged_share, ``SparseRunning.ProbeOpen, ``MagneticVacuum.OpenRest),
      (``SparseRunning.final_of_massless_averaged_sparse, ``VacuumShare.final_of_massless_averaged_share, ``SparseRunning.ProbeZero, ``MagneticVacuum.ZeroRest)] do
    let t := (← getConstInfo new).type
    unless t.getUsedConstants.contains ``PressureRatio.PressureFive && t.getUsedConstants.contains rest do throwError "expected PressureFive and {rest} in {new}"
    let s := t.replace fun e =>
      if e.isConstOf ``PressureRatio.PressureFive then some (mkConst ``VacuumShare.ShareFive)
      else if e.isConstOf rest then some (mkConst before)
      else none
    unless s == (← getConstInfo old).type do throwError "{new} differs from {old} outside PressureFive and {rest}"
  -- `PressureFive` says that `FiveAt` holds for some weights
  liftTermElabM do
    let some value := (← getConstInfo ``PressureRatio.PressureFive).value? | throwError "PressureFive has no value"
    lambdaTelescope value fun _ body => do
      unless body.isAppOfArity ``Exists 2 && body.appArg!.isLambda && body.appArg!.bindingBody!.isAppOf ``PressureRatio.FiveAt do throwError "PressureFive is not the existence of weights for FiveAt"
  let present := (← getConstInfo ``PressureRatio.FiveAt.mk).type.getUsedConstants
  for (f, leaf) in [(`size, ``LatticeDag.Energy.PartitionSize), (`comparison, ``PressureRatio.Comparison), (`floor, ``VacuumShare.LateFloor), (`shift, ``TrialShift.Narrow), (`sign, ``PressureRatio.AtScaleSign)] do
    unless (getStructureFields env ``PressureRatio.FiveAt).contains f && present.contains leaf do throwError "{leaf} is no leaf of FiveAt"
  unless (getStructureFields env ``PressureRatio.FiveAt).size == 5 do throwError "FiveAt has another number of fields"
  -- the programme differs only in the leaf about the running of the coupling
  for (new, old) in [(``SparseRunning.ProbeData, ``MagneticVacuum.Remaining), (``SparseRunning.ProbeOpen, ``MagneticVacuum.OpenRest), (``SparseRunning.ProbeZero, ``MagneticVacuum.ZeroRest)] do
    let was := fun f => if f == `onePair then `runningWitness else f
    unless (fields new).map was == fields old do throwError "the fields of {new} are not those of {old} with onePair for runningWitness"
    liftTermElabM do
      forallTelescope (← getConstInfo new).type fun args _ => do
        let fieldType (s f : Name) : MetaM Expr := do
          let some owner := findField? env s f | throwError "missing field {s}.{f}"
          let t ← inferType (mkAppN (mkConst (owner ++ f)) args)
          unless t.isForall && !t.bindingBody!.hasLooseBVars do throwError "unexpected projection type for {owner}.{f}"
          return t.bindingBody!
        for f in fields new do
          let (s, t) := (← fieldType new f, ← fieldType old (was f))
          let r := s.replace fun e => if e.isAppOfArity ``SparseRunning.NativePair 2 then some (mkApp (mkConst ``LatticeDag.Decay.RunningWitness) e.appFn!.appArg!) else none
          unless if f == `onePair then s != t && r == t else s == t do throwError "unexpected propositions for {new}.{f} and {old}.{was f}"
  -- the roots of `ChargedWave` are those of `SparseRunning` with `WaveOpen` or `WaveZero`, and nothing else differs
  for (new, old, rest, before) in [
      (``ChargedWave.final_of_open_wave, ``SparseRunning.final_of_open_sparse, ``ChargedWave.WaveOpen, ``SparseRunning.ProbeOpen),
      (``ChargedWave.final_of_massless_wave, ``SparseRunning.final_of_massless_sparse, ``ChargedWave.WaveZero, ``SparseRunning.ProbeZero),
      (``ChargedWave.final_of_open_averaged_wave, ``SparseRunning.final_of_open_averaged_sparse, ``ChargedWave.WaveOpen, ``SparseRunning.ProbeOpen),
      (``ChargedWave.final_of_massless_averaged_wave, ``SparseRunning.final_of_massless_averaged_sparse, ``ChargedWave.WaveZero, ``SparseRunning.ProbeZero)] do
    let t := (← getConstInfo new).type
    unless t.getUsedConstants.contains ``PressureRatio.PressureFive && t.getUsedConstants.contains rest do throwError "expected PressureFive and {rest} in {new}"
    unless t.replace (fun e => if e.isConstOf rest then some (mkConst before) else none) == (← getConstInfo old).type do throwError "{new} differs from {old} outside {rest}"
  for (new, old) in [(``ChargedWave.WaveData, ``SparseRunning.ProbeData), (``ChargedWave.WaveOpen, ``SparseRunning.ProbeOpen), (``ChargedWave.WaveZero, ``SparseRunning.ProbeZero)] do
    let was := fun f => if f == `charged then `onePair else f
    unless (fields new).map was == fields old do throwError "the fields of {new} are not those of {old} with charged for onePair"
    liftTermElabM do
      forallTelescope (← getConstInfo new).type fun args _ => do
        let fieldType (s f : Name) : MetaM Expr := do
          let some owner := findField? env s f | throwError "missing field {s}.{f}"
          let t ← inferType (mkAppN (mkConst (owner ++ f)) args)
          unless t.isForall && !t.bindingBody!.hasLooseBVars do throwError "unexpected projection type for {owner}.{f}"
          return t.bindingBody!
        for f in fields new do
          let (s, t) := (← fieldType new f, ← fieldType old (was f))
          let r := s.replace fun e => if e.isConstOf ``ChargedWave.Pair then some (mkConst ``SparseRunning.NativePair) else none
          unless if f == `charged then s != t && r == t else s == t do throwError "unexpected propositions for {new}.{f} and {old}.{was f}"
  -- the roots of `TraceSpin` are those of `ChargedWave` with `TripleOpen` or `TripleZero`, and nothing else differs
  for (new, old, rest, before) in [
      (``TraceSpin.final_of_open_triple, ``ChargedWave.final_of_open_wave, ``TraceSpin.TripleOpen, ``ChargedWave.WaveOpen),
      (``TraceSpin.final_of_massless_triple, ``ChargedWave.final_of_massless_wave, ``TraceSpin.TripleZero, ``ChargedWave.WaveZero),
      (``TraceSpin.final_of_open_averaged_triple, ``ChargedWave.final_of_open_averaged_wave, ``TraceSpin.TripleOpen, ``ChargedWave.WaveOpen),
      (``TraceSpin.final_of_massless_averaged_triple, ``ChargedWave.final_of_massless_averaged_wave, ``TraceSpin.TripleZero, ``ChargedWave.WaveZero)] do
    let t := (← getConstInfo new).type
    unless t.getUsedConstants.contains ``PressureRatio.PressureFive && t.getUsedConstants.contains rest do throwError "expected PressureFive and {rest} in {new}"
    unless t.replace (fun e => if e.isConstOf rest then some (mkConst before) else none) == (← getConstInfo old).type do throwError "{new} differs from {old} outside {rest}"
  for (new, old) in [(``TraceSpin.TripleData, ``ChargedWave.WaveData), (``TraceSpin.TripleOpen, ``ChargedWave.WaveOpen), (``TraceSpin.TripleZero, ``ChargedWave.WaveZero)] do
    let was := fun f => if f == `threeMultiplet then `halfMultiplet else f
    unless (fields new).map was == fields old do throwError "the fields of {new} are not those of {old} with threeMultiplet for halfMultiplet"
    liftTermElabM do
      forallTelescope (← getConstInfo new).type fun args _ => do
        let fieldType (s f : Name) : MetaM Expr := do
          let some owner := findField? env s f | throwError "missing field {s}.{f}"
          let t ← inferType (mkAppN (mkConst (owner ++ f)) args)
          unless t.isForall && !t.bindingBody!.hasLooseBVars do throwError "unexpected projection type for {owner}.{f}"
          return t.bindingBody!
        for f in fields new do
          let (s, t) := (← fieldType new f, ← fieldType old (was f))
          let r := s.replace fun e => if e.isConstOf ``TraceSpin.ThreeMultiplet then some (mkConst ``LatticeDag.Action.HalfMultiplet) else none
          unless if f == `threeMultiplet then s != t && r == t else s == t do throwError "unexpected propositions for {new}.{f} and {old}.{was f}"
  -- the roots of `AxialCurrent` are those of `TraceSpin` with `DottedOpen` or `DottedZero`, and nothing else differs.
  -- `twoMultiplet` has one more premise than `threeMultiplet`, the facts of the lattice limit
  for (new, old, rest, before) in [
      (``AxialCurrent.final_of_open_dotted, ``TraceSpin.final_of_open_triple, ``AxialCurrent.DottedOpen, ``TraceSpin.TripleOpen),
      (``AxialCurrent.final_of_massless_dotted, ``TraceSpin.final_of_massless_triple, ``AxialCurrent.DottedZero, ``TraceSpin.TripleZero),
      (``AxialCurrent.final_of_open_averaged_dotted, ``TraceSpin.final_of_open_averaged_triple, ``AxialCurrent.DottedOpen, ``TraceSpin.TripleOpen),
      (``AxialCurrent.final_of_massless_averaged_dotted, ``TraceSpin.final_of_massless_averaged_triple, ``AxialCurrent.DottedZero, ``TraceSpin.TripleZero)] do
    let t := (← getConstInfo new).type
    unless t.getUsedConstants.contains ``PressureRatio.PressureFive && t.getUsedConstants.contains rest do throwError "expected PressureFive and {rest} in {new}"
    unless t.replace (fun e => if e.isConstOf rest then some (mkConst before) else none) == (← getConstInfo old).type do throwError "{new} differs from {old} outside {rest}"
  for (new, old) in [(``AxialCurrent.DottedData, ``TraceSpin.TripleData), (``AxialCurrent.DottedOpen, ``TraceSpin.TripleOpen), (``AxialCurrent.DottedZero, ``TraceSpin.TripleZero)] do
    let was := fun f => if f == `twoMultiplet then `threeMultiplet else f
    unless (fields new).map was == fields old do throwError "the fields of {new} are not those of {old} with twoMultiplet for threeMultiplet"
    liftTermElabM do
      forallTelescope (← getConstInfo new).type fun args _ => do
        let fieldType (s f : Name) : MetaM Expr := do
          let some owner := findField? env s f | throwError "missing field {s}.{f}"
          let t ← inferType (mkAppN (mkConst (owner ++ f)) args)
          unless t.isForall && !t.bindingBody!.hasLooseBVars do throwError "unexpected projection type for {owner}.{f}"
          return t.bindingBody!
        for f in fields new do
          let (s, t) := (← fieldType new f, ← fieldType old (was f))
          let ok ← if f == `twoMultiplet then
              forallTelescope s fun xs body => do
                let facts := xs.back!
                unless (← inferType facts).getUsedConstants.contains ``LatticeDag.FieldNodes.LatticeFacts do throwError "expected the premise LatticeFacts in {new}.{f}"
                let body := body.replace fun e => if e.isConstOf ``AxialCurrent.TwoMultiplet then some (mkConst ``TraceSpin.ThreeMultiplet) else none
                return s != t && (← mkForallFVars xs.pop body) == t
            else pure (s == t)
          unless ok do throwError "unexpected propositions for {new}.{f} and {old}.{was f}"
  -- the roots of `FrameRotations` are those of `AxialCurrent` with `StagedOpen` or `StagedZero`, and nothing else differs.
  -- `Staged P` stands where `ShortDistanceFrame freeM P` stood, and `Input P n` where `TwoMultiplet P` stood
  for (new, old, rest, before) in [
      (``FrameRotations.final_of_open_staged, ``AxialCurrent.final_of_open_dotted, ``FrameRotations.StagedOpen, ``AxialCurrent.DottedOpen),
      (``FrameRotations.final_of_massless_staged, ``AxialCurrent.final_of_massless_dotted, ``FrameRotations.StagedZero, ``AxialCurrent.DottedZero),
      (``FrameRotations.final_of_open_averaged_staged, ``AxialCurrent.final_of_open_averaged_dotted, ``FrameRotations.StagedOpen, ``AxialCurrent.DottedOpen),
      (``FrameRotations.final_of_massless_averaged_staged, ``AxialCurrent.final_of_massless_averaged_dotted, ``FrameRotations.StagedZero, ``AxialCurrent.DottedZero)] do
    let t := (← getConstInfo new).type
    unless t.getUsedConstants.contains ``PressureRatio.PressureFive && t.getUsedConstants.contains rest do throwError "expected PressureFive and {rest} in {new}"
    unless t.replace (fun e => if e.isConstOf rest then some (mkConst before) else none) == (← getConstInfo old).type do throwError "{new} differs from {old} outside {rest}"
  for (new, old) in [(``FrameRotations.StagedData, ``AxialCurrent.DottedData), (``FrameRotations.StagedOpen, ``AxialCurrent.DottedOpen), (``FrameRotations.StagedZero, ``AxialCurrent.DottedZero)] do
    let was := fun f => if f == `stagedFrame then `shortDistanceFrame else if f == `measuredLaw then `twoMultiplet else f
    unless (fields new).map was == fields old do throwError "the fields of {new} are not those of {old} with stagedFrame for shortDistanceFrame and measuredLaw for twoMultiplet"
    liftTermElabM do
      forallTelescope (← getConstInfo new).type fun args _ => do
        let fieldType (s f : Name) : MetaM Expr := do
          let some owner := findField? env s f | throwError "missing field {s}.{f}"
          let t ← inferType (mkAppN (mkConst (owner ++ f)) args)
          unless t.isForall && !t.bindingBody!.hasLooseBVars do throwError "unexpected projection type for {owner}.{f}"
          return t.bindingBody!
        for f in fields new do
          let (s, t) := (← fieldType new f, ← fieldType old (was f))
          let r := s.replace fun e =>
            if e.isConstOf ``FrameRotations.Staged then some (mkApp (mkConst ``LatticeDag.RingSplit.ShortDistanceFrame) (mkConst ``LatticeDag.RingSplit.FreeModel.freeM))
            else if e.isAppOfArity ``ChiralAlignment.Input 2 then some (mkApp (mkConst ``AxialCurrent.TwoMultiplet) e.appFn!.appArg!) else none
          unless r == t && (s != t) == (f == `stagedFrame || f == `measuredLaw) do throwError "unexpected propositions for {new}.{f} and {old}.{was f}"
  -- the roots of `LatticeCharacter` are those of `FrameRotations` with `CharacterOpen` or `CharacterZero`, and nothing else differs.
  -- `chargeTwo : ChargeTwo P D.G (zeroWords o)` stands where `latticeCharge` stood, which asked for a character `LatticeCharge` at each limit theory
  for (new, old, rest, before) in [
      (``LatticeCharacter.final_of_open_character, ``FrameRotations.final_of_open_staged, ``LatticeCharacter.CharacterOpen, ``FrameRotations.StagedOpen),
      (``LatticeCharacter.final_of_massless_character, ``FrameRotations.final_of_massless_staged, ``LatticeCharacter.CharacterZero, ``FrameRotations.StagedZero),
      (``LatticeCharacter.final_of_open_averaged_character, ``FrameRotations.final_of_open_averaged_staged, ``LatticeCharacter.CharacterOpen, ``FrameRotations.StagedOpen),
      (``LatticeCharacter.final_of_massless_averaged_character, ``FrameRotations.final_of_massless_averaged_staged, ``LatticeCharacter.CharacterZero, ``FrameRotations.StagedZero)] do
    let t := (← getConstInfo new).type
    unless t.getUsedConstants.contains ``PressureRatio.PressureFive && t.getUsedConstants.contains rest do throwError "expected PressureFive and {rest} in {new}"
    unless t.replace (fun e => if e.isConstOf rest then some (mkConst before) else none) == (← getConstInfo old).type do throwError "{new} differs from {old} outside {rest}"
  for (new, old) in [(``LatticeCharacter.CharacterData, ``FrameRotations.StagedData), (``LatticeCharacter.CharacterOpen, ``FrameRotations.StagedOpen), (``LatticeCharacter.CharacterZero, ``FrameRotations.StagedZero)] do
    let was := fun f => if f == `chargeTwo then `latticeCharge else f
    unless (fields new).map was == fields old do throwError "the fields of {new} are not those of {old} with chargeTwo for latticeCharge"
    liftTermElabM do
      forallTelescope (← getConstInfo new).type fun args _ => do
        let fieldType (s f : Name) : MetaM Expr := do
          let some owner := findField? env s f | throwError "missing field {s}.{f}"
          let t ← inferType (mkAppN (mkConst (owner ++ f)) args)
          unless t.isForall && !t.bindingBody!.hasLooseBVars do throwError "unexpected projection type for {owner}.{f}"
          return t.bindingBody!
        for f in fields new do
          let (s, t) := (← fieldType new f, ← fieldType old (was f))
          let ok := if f == `chargeTwo then s.isAppOfArity ``LatticeCharacter.ChargeTwo 3 && t.getUsedConstants.contains ``LatticeDag.RingSplit.LatticeCharge else s == t
          unless ok do throwError "unexpected propositions for {new}.{f} and {old}.{was f}"
  -- the roots of `IndexRoot` are those of `LatticeCharacter` with `TurnOpen` or `TurnZero`, and nothing else differs.
  -- `turn : NullTwist.exteriorTest o.R0 D.G`, a condition on the choice of the fields, stands where the leaf `chargeTwo : ChargeTwo P D.G (zeroWords o)` stood
  for (new, old, rest, before) in [
      (``IndexRoot.final_of_open_index, ``LatticeCharacter.final_of_open_character, ``IndexRoot.TurnOpen, ``LatticeCharacter.CharacterOpen),
      (``IndexRoot.final_of_massless_index, ``LatticeCharacter.final_of_massless_character, ``IndexRoot.TurnZero, ``LatticeCharacter.CharacterZero),
      (``IndexRoot.final_of_open_averaged_index, ``LatticeCharacter.final_of_open_averaged_character, ``IndexRoot.TurnOpen, ``LatticeCharacter.CharacterOpen),
      (``IndexRoot.final_of_massless_averaged_index, ``LatticeCharacter.final_of_massless_averaged_character, ``IndexRoot.TurnZero, ``LatticeCharacter.CharacterZero)] do
    let t := (← getConstInfo new).type
    unless t.getUsedConstants.contains ``PressureRatio.PressureFive && t.getUsedConstants.contains rest do throwError "expected PressureFive and {rest} in {new}"
    unless t.replace (fun e => if e.isConstOf rest then some (mkConst before) else none) == (← getConstInfo old).type do throwError "{new} differs from {old} outside {rest}"
  for (new, old) in [(``IndexRoot.TurnData, ``LatticeCharacter.CharacterData), (``IndexRoot.TurnOpen, ``LatticeCharacter.CharacterOpen), (``IndexRoot.TurnZero, ``LatticeCharacter.CharacterZero)] do
    let was := fun f => if f == `turn then `chargeTwo else f
    unless (fields new).map was == fields old do throwError "the fields of {new} are not those of {old} with turn for chargeTwo"
    liftTermElabM do
      forallTelescope (← getConstInfo new).type fun args _ => do
        let fieldType (s f : Name) : MetaM Expr := do
          let some owner := findField? env s f | throwError "missing field {s}.{f}"
          let t ← inferType (mkAppN (mkConst (owner ++ f)) args)
          unless t.isForall && !t.bindingBody!.hasLooseBVars do throwError "unexpected projection type for {owner}.{f}"
          return t.bindingBody!
        for f in fields new do
          let (s, t) := (← fieldType new f, ← fieldType old (was f))
          let ok := if f == `turn then s.isAppOfArity ``NullTwist.exteriorTest 3 && t.isAppOfArity ``LatticeCharacter.ChargeTwo 3 else s == t
          unless ok do throwError "unexpected propositions for {new}.{f} and {old}.{was f}"
  -- the present roots are those of `IndexRoot` with `StageOpen` or `StageZero`, and nothing else differs.
  -- the period from which `reflectionPositive`, `contact` and `contactZero` hold may depend on the weight of the labels; the other fields are the same propositions
  for (new, old, rest, before) in [
      (``NativeStages.final_of_open_stages, ``IndexRoot.final_of_open_index, ``NativeStages.StageOpen, ``IndexRoot.TurnOpen),
      (``NativeStages.final_of_massless_stages, ``IndexRoot.final_of_massless_index, ``NativeStages.StageZero, ``IndexRoot.TurnZero),
      (``NativeStages.final_of_open_averaged_stages, ``IndexRoot.final_of_open_averaged_index, ``NativeStages.StageOpen, ``IndexRoot.TurnOpen),
      (``NativeStages.final_of_massless_averaged_stages, ``IndexRoot.final_of_massless_averaged_index, ``NativeStages.StageZero, ``IndexRoot.TurnZero)] do
    let t := (← getConstInfo new).type
    unless t.getUsedConstants.contains ``PressureRatio.PressureFive && t.getUsedConstants.contains rest do throwError "expected PressureFive and {rest} in {new}"
    unless t.replace (fun e => if e.isConstOf rest then some (mkConst before) else none) == (← getConstInfo old).type do throwError "{new} differs from {old} outside {rest}"
  for (new, old) in [(``NativeStages.StageData, ``IndexRoot.TurnData), (``NativeStages.StageOpen, ``IndexRoot.TurnOpen), (``NativeStages.StageZero, ``IndexRoot.TurnZero)] do
    unless fields new == fields old do throwError "the fields of {new} are not those of {old}"
    liftTermElabM do
      forallTelescope (← getConstInfo new).type fun args _ => do
        let fieldType (s f : Name) : MetaM Expr := do
          let some owner := findField? env s f | throwError "missing field {s}.{f}"
          let t ← inferType (mkAppN (mkConst (owner ++ f)) args)
          unless t.isForall && !t.bindingBody!.hasLooseBVars do throwError "unexpected projection type for {owner}.{f}"
          return t.bindingBody!
        for f in fields new do
          let (s, t) := (← fieldType new f, ← fieldType old f)
          let (now, was) := (s.getUsedConstants.contains, t.getUsedConstants.contains)
          let ok := if f == `reflectionPositive then now ``NativeWindow.PositiveAt && was ``LatticeDag.Ordered.ReflectionPositiveO
            else if f == `contact then now ``NativeWindow.massiveAt && now ``NativeWindow.zeroAt && was ``FixedWords.ContactN
            else if f == `contactZero then now ``NativeWindow.zeroAt && was ``LatticeDag.Ordered.ContactIsLowerN
            else s == t
          unless ok do throwError "unexpected propositions for {new}.{f} and {old}.{f}"
  -- the leaves that were exchanged are used nowhere else in the present lists
  for s in [``PressureRatio.FiveAt, ``NativeStages.StageData, ``NativeStages.StageOpen, ``NativeStages.StageZero] do
    for leaf in [``LatticeDag.Ordered.ReflectionPositiveO, ``FixedWords.ContactN, ``LatticeDag.Ordered.ContactIsLowerN, ``LatticeCharacter.ChargeTwo, ``LatticeDag.RingSplit.LatticeCharge, ``LatticeDag.RingSplit.ShortDistanceFrame, ``AxialCurrent.TwoMultiplet, ``LatticeDag.Action.HalfMultiplet, ``TraceSpin.ThreeMultiplet, ``MassScalar.LocalMultiplet, ``SparseRunning.NativePair, ``VacuumShare.Visible, ``VacuumShare.WeightedSign, ``LatticeDag.Decay.RunningWitness, ``LatticeDag.NameList.RSquareHalf, ``LatticeDag.Ordered.FilledCellsO,
        ``LatticeDag.Xi.TwistedPair, ``LatticeDag.Split.PeriodicEstimate] do
      if (← getConstInfo (s ++ `mk)).type.getUsedConstants.contains leaf then throwError "{leaf} is still a leaf of {s}"
    for leaf in [``LatticeDag.Energy.CouplingShift, ``LatticeDag.Energy.TwistBound, ``FirstPeriod.PointFloor, ``LatticeDag.Energy.EnergyNonneg, ``LatticeDag.Energy.EnergyGrowth, ``Recon.ScalarShift,
        ``LatticeDag.Energy.SmallBoxes, ``LatticeDag.Energy.CouplingRate, ``LatticeDag.Energy.PartitionBound, ``LatticeDag.Energy.Formulas] do
      if (← getConstInfo (s ++ `mk)).type.getUsedConstants.contains leaf then throwError "{leaf} is still a leaf of {s}"
  for (group, s) in [("family", ``PressureRatio.FiveAt), ("programme", ``NativeStages.StageOpen), ("massless", ``NativeStages.StageZero)] do
    for f in fields s do unless f == `turn do logInfo m!"left {group} {f}"

#open_leaves_left
