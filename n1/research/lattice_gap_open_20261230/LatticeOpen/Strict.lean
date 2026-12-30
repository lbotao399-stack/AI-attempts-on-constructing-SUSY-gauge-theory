import LatticeOpen.Massless
import PositiveMass.Strict

/-!
# The same leaves give the theorem with strictly positive gluino masses

Upstream's package `mass_gap_d01_ordered_mass_comparison_20261230` [#2045] proves `LatticeGap.Final ↔ PositiveMass.StrictFinal` (`PositiveMass.strict_final`). `StrictFinal` is `Final` for a trajectory
with bare gluino mass `> 0` on every lattice. So the open leaves at gluino mass 0 are also enough for positive masses. The number of open leaves stays the same, 32.
-/

noncomputable section

open GoT GoT.Theory LatticeGap LatticeDag LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Split LatticeDag.NameList LatticeDag.Construct

namespace LatticeOpen

/-- **Strictly positive masses from the leaves at mass 0.** The hypotheses are those of `final_of_massless`.

What the mass is: the theorem **chooses** it, after the lattices and the fields at mass 0 are given. It adds one number `> 0` for each cutoff `N`, the same for all periods, and so small that the limits do
not change. It is **not** the prescribed mass of #1628 (`m = a ρ`, fixed before the words are compared): that mass needs `final_of_open` with its two leaves about positive mass.
With the weaker forms of three leaves use `PositiveMass.strict_final.mp (final_of_massless_weak ..)`. -/
theorem strictFinal_of_massless {fam : CouplingFamily} {j l K : ℕ} (lat : Energy.Lattices fam j l) (hK : 0 < K) (S : Energy.Disk fam) {C₁ : ℝ} (h0 : 0 < C₁)
    (hI : fam.lo + 4 * C₁ ≤ fam.hi) {W : ℕ → ℕ → ℂ → ℂ} (form : Energy.Formulas S W) (est : Recon.ScalarEstimates S l K C₁) {Q : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂MeasureTheory.volume.restrict (Energy.cut fam h0 (Recon.room h0 hI)).I, Q n δ)
    (rest : ∀ δ ∈ (Energy.cut fam h0 (Recon.room h0 hI)).I, (∀ n, Q n δ) → ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c), Energy.Choice ((fam.tr δ).sub p c hp hc) →
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'), massless P.tr = massless (((fam.tr δ).sub p c hp hc).sub p' c' hp' hc') ∧
        ∃ op D X n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ OneMap.Renorm X D ∧ ListConditions n ∧ Recon.Quarter.QuarterConditions P.R n ∧ Massless P D o ∧ MasslessLeaves P op D X n o) : PositiveMass.StrictFinal :=
  PositiveMass.strict_final.mp (final_of_massless lat hK S h0 hI form est cond rest)

end LatticeOpen

/-! Checked at compile time: the statement is that of `final_of_massless` with `StrictFinal` in place of `Final`. -/

open Lean Elab Command in
run_cmd do
  let t := (← getConstInfo ``LatticeOpen.strictFinal_of_massless).type
  let s := t.replace fun e => if e.isConstOf ``PositiveMass.StrictFinal then some (mkConst ``LatticeGap.Final) else none
  unless t != s && s == (← getConstInfo ``LatticeOpen.final_of_massless).type do throwError "the hypotheses are not those of final_of_massless"
