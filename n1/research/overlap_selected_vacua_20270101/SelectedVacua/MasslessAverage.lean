import SelectedVacua.Range
import SelectedVacua.Stages
import LatticeCharacter.Existence

/-! Keep the exact-zero averaged inputs of NativeStages. Return to the maps supplied at the selected coupling. -/

noncomputable section

open Filter Topology Set Function
open scoped InnerProductSpace
open GoT GoT.Theory LatticeGap MeasureTheory
namespace SelectedVacua

open LatticeDag LatticeDag.BoundsSplit LatticeDag.Energy LatticeDag.Compact
open LatticeDag.FieldNodes LatticeDag.Split LatticeDag.NameList LatticeDag.Construct
open LatticeDag.ChargeWitness LatticeOpen NativeStages

theorem covered_of_massless_averaged_stages {fam : CouplingFamily} {j l K : ℕ} (lat : Energy.Lattices fam j l) (hK : 0 < K) (S : Energy.Disk fam) {C₁ : ℝ} (h0 : 0 < C₁)
    (hI : fam.lo + 4 * C₁ ≤ fam.hi) (est : PressureRatio.PressureFive S l K C₁) {Q : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂MeasureTheory.volume.restrict (Energy.cut fam h0 (Recon.room h0 hI)).I, Q n δ)
    (rest : ∀ δ ∈ (Energy.cut fam h0 (Recon.room h0 hI)).I, (∀ n, Q n δ) → ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c), Energy.Choice ((fam.tr δ).sub p c hp hc) →
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'), massless P.tr = massless (((fam.tr δ).sub p c hp hc).sub p' c' hp' hc') ∧
        ∃ op D X n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ (∃ k, AveragedRenorm X D k) ∧ ListConditions n ∧ Recon.Quarter.QuarterConditions P.R n ∧ Massless P D o ∧ StageZero P op D X n o) :
    Covered S l K C₁ Q true := by
  refine cover lat hK S h0 hI est cond fun δ hδ hQ p c hp hc ch lower => ?_
  obtain ⟨P, p', c', hp', hc', e, op, D, X, n, o, a, ⟨_,r⟩, li, q, m, h⟩ := rest δ hδ hQ p c hp hc ch lower
  have ex : ExplicitLattice P.tr j _ := ExplicitLattice.of_massless e (((lat.explicit δ).sub hp hc).sub hp' hc')
  have g := ex.grid a
  have cp := choice_of_massless e (ch.sub hp' hc')
  exact ⟨p ∘ p', c ∘ c', hp.comp hp', hc.comp hc', P, X, e, fun _ => m.mass, cp,
    on_massless_stage h m g (r.renorm g.sites) cp li q⟩

end SelectedVacua

#print axioms SelectedVacua.covered_of_massless_averaged_stages
