import ChiralAlignment.Programme
import PressureRatio.Inputs
import SlopeSelection.Averaged

/-! Adapted from AxialCurrent.Existence at the pinned commit. Use measured A fluxes and the dotted law at the actual fixed names on every selected programme. -/

noncomputable section
open Filter Topology Function GoT LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Split LatticeDag.ChargeWitness
namespace ChiralAlignment

open PressureRatio

open MagneticVacuum

open MeasureTheory LatticeDag.Compact
open LatticeGap LatticeDag LatticeDag.Energy

open GoT GoT.Theory LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Split
open LatticeDag.NameList LatticeDag.Construct LatticeOpen

theorem existence_of_open_calibrated {fam : CouplingFamily} {j l K : ℕ} (lat : Energy.Lattices fam j l) (hK : 0 < K) (S : Energy.Disk fam) {C₁ : ℝ} (h0 : 0 < C₁)
    (hI : fam.lo + 4 * C₁ ≤ fam.hi) (est : PressureRatio.PressureFive S l K C₁) {Q : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂MeasureTheory.volume.restrict (Energy.cut fam h0 (Recon.room h0 hI)).I, Q n δ)
    (rest : ∀ δ ∈ (Energy.cut fam h0 (Recon.room h0 hI)).I, (∀ n, Q n δ) → ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c), Energy.Choice ((fam.tr δ).sub p c hp hc) →
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'), massless P.tr = massless (((fam.tr δ).sub p c hp hc).sub p' c' hp' hc') ∧
        ∃ op D X n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ OneMap.Renorm X D ∧ ListConditions n ∧ Recon.Quarter.QuarterConditions P.R n ∧ CalibratedOpen P op D X n o) : LatticeGap.Existence := by
  obtain ⟨u,est⟩ := est
  obtain ⟨δ, hδ, hQ, p, c, hp, hc, ch, lower⟩ :=
    PressureRatio.choose_pressure lat hK S h0 hI est.size est.comparison est.floor est.shift est.sign cond
  obtain ⟨P, p', c', hp', hc', e, op, D, X, n, o, a, r, li, q, h⟩ := rest δ hδ hQ p c hp hc ch lower
  have ex : ExplicitLattice P.tr j _ := ExplicitLattice.of_massless e (((lat.explicit δ).sub hp hc).sub hp' hc')
  have g := ex.grid a
  have cp := choice_of_massless e (ch.sub hp' hc')
  exact on_programme h g r cp li q

theorem existence_of_massless_calibrated {fam : CouplingFamily} {j l K : ℕ} (lat : Energy.Lattices fam j l) (hK : 0 < K) (S : Energy.Disk fam) {C₁ : ℝ} (h0 : 0 < C₁)
    (hI : fam.lo + 4 * C₁ ≤ fam.hi) (est : PressureRatio.PressureFive S l K C₁) {Q : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂MeasureTheory.volume.restrict (Energy.cut fam h0 (Recon.room h0 hI)).I, Q n δ)
    (rest : ∀ δ ∈ (Energy.cut fam h0 (Recon.room h0 hI)).I, (∀ n, Q n δ) → ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c), Energy.Choice ((fam.tr δ).sub p c hp hc) →
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'), massless P.tr = massless (((fam.tr δ).sub p c hp hc).sub p' c' hp' hc') ∧
        ∃ op D X n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ OneMap.Renorm X D ∧ ListConditions n ∧ Recon.Quarter.QuarterConditions P.R n ∧ Massless P D o ∧ CalibratedZero P op D X n o) : LatticeGap.Existence := by
  obtain ⟨u,est⟩ := est
  obtain ⟨δ, hδ, hQ, p, c, hp, hc, ch, lower⟩ :=
    PressureRatio.choose_pressure lat hK S h0 hI est.size est.comparison est.floor est.shift est.sign cond
  obtain ⟨P, p', c', hp', hc', e, op, D, X, n, o, a, r, li, q, m, h⟩ := rest δ hδ hQ p c hp hc ch lower
  have ex : ExplicitLattice P.tr j _ := ExplicitLattice.of_massless e (((lat.explicit δ).sub hp hc).sub hp' hc')
  have g := ex.grid a
  have cp := choice_of_massless e (ch.sub hp' hc')
  exact on_programme (h.on_zero m) g r cp li q

theorem existence_of_open_averaged_calibrated {fam : CouplingFamily} {j l K : ℕ} (lat : Energy.Lattices fam j l) (hK : 0 < K) (S : Energy.Disk fam) {C₁ : ℝ} (h0 : 0 < C₁)
    (hI : fam.lo + 4 * C₁ ≤ fam.hi) (est : PressureRatio.PressureFive S l K C₁) {Q : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂MeasureTheory.volume.restrict (Energy.cut fam h0 (Recon.room h0 hI)).I, Q n δ)
    (rest : ∀ δ ∈ (Energy.cut fam h0 (Recon.room h0 hI)).I, (∀ n, Q n δ) → ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c), Energy.Choice ((fam.tr δ).sub p c hp hc) →
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'), massless P.tr = massless (((fam.tr δ).sub p c hp hc).sub p' c' hp' hc') ∧
        ∃ op D X n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ (∃ k, AveragedRenorm X D k) ∧ ListConditions n ∧ Recon.Quarter.QuarterConditions P.R n ∧ CalibratedOpen P op D X n o) : LatticeGap.Existence := by
  refine ChiralAlignment.existence_of_open_calibrated lat hK S h0 hI est cond fun δ hδ hQ p c hp hc ch lower => ?_
  obtain ⟨P, p', c', hp', hc', e, op, D, X, n, o, a, ⟨k, r⟩, li, q, h⟩ := rest δ hδ hQ p c hp hc ch lower
  have ex : ExplicitLattice P.tr j _ := ExplicitLattice.of_massless e (((lat.explicit δ).sub hp hc).sub hp' hc')
  exact ⟨P, p', c', hp', hc', e, op, D, X, n, o, a, r.renorm (ex.grid a).sites, li, q, h⟩

theorem existence_of_massless_averaged_calibrated {fam : CouplingFamily} {j l K : ℕ} (lat : Energy.Lattices fam j l) (hK : 0 < K) (S : Energy.Disk fam) {C₁ : ℝ} (h0 : 0 < C₁)
    (hI : fam.lo + 4 * C₁ ≤ fam.hi) (est : PressureRatio.PressureFive S l K C₁) {Q : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂MeasureTheory.volume.restrict (Energy.cut fam h0 (Recon.room h0 hI)).I, Q n δ)
    (rest : ∀ δ ∈ (Energy.cut fam h0 (Recon.room h0 hI)).I, (∀ n, Q n δ) → ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c), Energy.Choice ((fam.tr δ).sub p c hp hc) →
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'), massless P.tr = massless (((fam.tr δ).sub p c hp hc).sub p' c' hp' hc') ∧
        ∃ op D X n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ (∃ k, AveragedRenorm X D k) ∧ ListConditions n ∧ Recon.Quarter.QuarterConditions P.R n ∧ Massless P D o ∧ CalibratedZero P op D X n o) : LatticeGap.Existence := by
  refine ChiralAlignment.existence_of_massless_calibrated lat hK S h0 hI est cond fun δ hδ hQ p c hp hc ch lower => ?_
  obtain ⟨P, p', c', hp', hc', e, op, D, X, n, o, a, ⟨k, r⟩, li, q, m, h⟩ := rest δ hδ hQ p c hp hc ch lower
  have ex : ExplicitLattice P.tr j _ := ExplicitLattice.of_massless e (((lat.explicit δ).sub hp hc).sub hp' hc')
  exact ⟨P, p', c', hp', hc', e, op, D, X, n, o, a, r.renorm (ex.grid a).sites, li, q, m, h⟩

end ChiralAlignment


#print axioms ChiralAlignment.existence_of_open_calibrated
#print axioms ChiralAlignment.existence_of_massless_calibrated
#print axioms ChiralAlignment.existence_of_open_averaged_calibrated
#print axioms ChiralAlignment.existence_of_massless_averaged_calibrated
