import SlopeSelection.Choice
import LatticeOpen.Massless

/-! The two original LatticeOpen entry points with Seven instead of
ScalarEstimates. The programme and every premise after selection are unchanged.
The proof follows LatticeOpen.Final, LatticeDag.Split.Root and LatticeDag.Root. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

open LatticeGap LatticeDag LatticeDag.Energy

open GoT GoT.Theory LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Split
open LatticeDag.NameList LatticeDag.Construct LatticeOpen

theorem final_of_open {fam : CouplingFamily} {j l K : ℕ} (lat : Energy.Lattices fam j l) (hK : 0 < K) (S : Energy.Disk fam) {C₁ : ℝ} (h0 : 0 < C₁)
    (hI : fam.lo + 4 * C₁ ≤ fam.hi) {W : ℕ → ℕ → ℂ → ℂ} (form : Energy.Formulas S W) (est : Seven S l K C₁) {Q : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂MeasureTheory.volume.restrict (Energy.cut fam h0 (Recon.room h0 hI)).I, Q n δ)
    (rest : ∀ δ ∈ (Energy.cut fam h0 (Recon.room h0 hI)).I, (∀ n, Q n δ) → ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c), Energy.Choice ((fam.tr δ).sub p c hp hc) →
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'), massless P.tr = massless (((fam.tr δ).sub p c hp hc).sub p' c' hp' hc') ∧
        ∃ op D X n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ OneMap.Renorm X D ∧ ListConditions n ∧ Recon.Quarter.QuarterConditions P.R n ∧ OpenLeaves P op D X n o) : Final := by
  obtain ⟨δ,hδ,hQ,p,c,hp,hc,ch,lower⟩ := choose_lattice lat hK S h0 hI form est cond
  obtain ⟨P, p', c', hp', hc', e, op, D, X, n, o, a, r, li, q, h⟩ := rest δ hδ hQ p c hp hc ch lower
  have ex : ExplicitLattice P.tr j _ := ExplicitLattice.of_massless e (((lat.explicit δ).sub hp hc).sub hp' hc')
  have g := ex.grid a
  have la := h.lattice g r li
  have cp := choice_of_massless e (ch.sub hp' hc')
  obtain ⟨t, E, part⟩ := programme_of_small P op D X n o cp LatticeOpen.closed
    LatticeOpen.small g la (h.after cp g la q)
  have cl := LatticeOpen.closed
  exact final_of_leaves (withLimit P t) E D part.bounds part.fields part.adjoint cl.closed
    part.equations cl.vacua cl.constant cl.ward cl.torus cl.shell part.chosen part.sectors cp
    part.named part.name part.oddNames part.flux part.cons cl.real cl.wardReal part.charges
    part.ring cl.average (auxOf X t) part.xi part.renorm (fieldsOf o t) part.contact part.ordered

theorem final_of_massless {fam : CouplingFamily} {j l K : ℕ} (lat : Energy.Lattices fam j l) (hK : 0 < K) (S : Energy.Disk fam) {C₁ : ℝ} (h0 : 0 < C₁)
    (hI : fam.lo + 4 * C₁ ≤ fam.hi) {W : ℕ → ℕ → ℂ → ℂ} (form : Energy.Formulas S W) (est : Seven S l K C₁) {Q : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂MeasureTheory.volume.restrict (Energy.cut fam h0 (Recon.room h0 hI)).I, Q n δ)
    (rest : ∀ δ ∈ (Energy.cut fam h0 (Recon.room h0 hI)).I, (∀ n, Q n δ) → ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c), Energy.Choice ((fam.tr δ).sub p c hp hc) →
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'), massless P.tr = massless (((fam.tr δ).sub p c hp hc).sub p' c' hp' hc') ∧
        ∃ op D X n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ OneMap.Renorm X D ∧ ListConditions n ∧ Recon.Quarter.QuarterConditions P.R n ∧ Massless P D o ∧ MasslessLeaves P op D X n o) : Final := by
  refine SlopeSelection.final_of_open lat hK S h0 hI form est cond fun δ hδ hQ p c hp hc ch lower => ?_
  obtain ⟨P, p', c', hp', hc', e, op, D, X, n, o, a, r, li, q, m, h⟩ := rest δ hδ hQ p c hp hc ch lower
  exact ⟨P, p', c', hp', hc', e, op, D, X, n, o, a, r, li, q, h.open m⟩

end SlopeSelection

#print axioms SlopeSelection.final_of_open
#print axioms SlopeSelection.final_of_massless
