import LatticeCharacter.Final
import IndexRoot.Inputs

/-! The four root theorems of LatticeCharacter with the condition `turn` in place of the leaf `ChargeTwo`. The index theorem `LatticeLinks.four` closes the gap between the two. Adapted from LatticeCharacter.Final; nothing else changes. -/

noncomputable section
open Filter Topology Function GoT LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Split LatticeDag.ChargeWitness
namespace IndexRoot
open LatticeCharacter

open PressureRatio

open MagneticVacuum

open MeasureTheory LatticeDag.Compact
open LatticeGap LatticeDag LatticeDag.Energy

open GoT GoT.Theory LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Split
open LatticeDag.NameList LatticeDag.Construct LatticeOpen

theorem final_of_open_index {fam : CouplingFamily} {j l K : ℕ} (lat : Energy.Lattices fam j l) (hK : 0 < K) (S : Energy.Disk fam) {C₁ : ℝ} (h0 : 0 < C₁)
    (hI : fam.lo + 4 * C₁ ≤ fam.hi) (est : PressureRatio.PressureFive S l K C₁) {Q : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂MeasureTheory.volume.restrict (Energy.cut fam h0 (Recon.room h0 hI)).I, Q n δ)
    (rest : ∀ δ ∈ (Energy.cut fam h0 (Recon.room h0 hI)).I, (∀ n, Q n δ) → ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c), Energy.Choice ((fam.tr δ).sub p c hp hc) →
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'), massless P.tr = massless (((fam.tr δ).sub p c hp hc).sub p' c' hp' hc') ∧
        ∃ op D X n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ OneMap.Renorm X D ∧ ListConditions n ∧ Recon.Quarter.QuarterConditions P.R n ∧ TurnOpen P op D X n o) : Final :=
  LatticeCharacter.final_of_open_character lat hK S h0 hI est cond fun δ hδ hQ p c hp hc ch v => by
    obtain ⟨P, p', c', hp', hc', e, op, D, X, n, o, a, r, l, c, t⟩ := rest δ hδ hQ p c hp hc ch v
    exact ⟨P, p', c', hp', hc', e, op, D, X, n, o, a, r, l, c, t.character⟩

theorem final_of_massless_index {fam : CouplingFamily} {j l K : ℕ} (lat : Energy.Lattices fam j l) (hK : 0 < K) (S : Energy.Disk fam) {C₁ : ℝ} (h0 : 0 < C₁)
    (hI : fam.lo + 4 * C₁ ≤ fam.hi) (est : PressureRatio.PressureFive S l K C₁) {Q : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂MeasureTheory.volume.restrict (Energy.cut fam h0 (Recon.room h0 hI)).I, Q n δ)
    (rest : ∀ δ ∈ (Energy.cut fam h0 (Recon.room h0 hI)).I, (∀ n, Q n δ) → ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c), Energy.Choice ((fam.tr δ).sub p c hp hc) →
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'), massless P.tr = massless (((fam.tr δ).sub p c hp hc).sub p' c' hp' hc') ∧
        ∃ op D X n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ OneMap.Renorm X D ∧ ListConditions n ∧ Recon.Quarter.QuarterConditions P.R n ∧ Massless P D o ∧ TurnZero P op D X n o) : Final :=
  LatticeCharacter.final_of_massless_character lat hK S h0 hI est cond fun δ hδ hQ p c hp hc ch v => by
    obtain ⟨P, p', c', hp', hc', e, op, D, X, n, o, a, r, l, c, m, t⟩ := rest δ hδ hQ p c hp hc ch v
    exact ⟨P, p', c', hp', hc', e, op, D, X, n, o, a, r, l, c, m, t.character⟩

theorem final_of_open_averaged_index {fam : CouplingFamily} {j l K : ℕ} (lat : Energy.Lattices fam j l) (hK : 0 < K) (S : Energy.Disk fam) {C₁ : ℝ} (h0 : 0 < C₁)
    (hI : fam.lo + 4 * C₁ ≤ fam.hi) (est : PressureRatio.PressureFive S l K C₁) {Q : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂MeasureTheory.volume.restrict (Energy.cut fam h0 (Recon.room h0 hI)).I, Q n δ)
    (rest : ∀ δ ∈ (Energy.cut fam h0 (Recon.room h0 hI)).I, (∀ n, Q n δ) → ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c), Energy.Choice ((fam.tr δ).sub p c hp hc) →
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'), massless P.tr = massless (((fam.tr δ).sub p c hp hc).sub p' c' hp' hc') ∧
        ∃ op D X n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ (∃ k, AveragedRenorm X D k) ∧ ListConditions n ∧ Recon.Quarter.QuarterConditions P.R n ∧ TurnOpen P op D X n o) : Final :=
  LatticeCharacter.final_of_open_averaged_character lat hK S h0 hI est cond fun δ hδ hQ p c hp hc ch v => by
    obtain ⟨P, p', c', hp', hc', e, op, D, X, n, o, a, r, l, c, t⟩ := rest δ hδ hQ p c hp hc ch v
    exact ⟨P, p', c', hp', hc', e, op, D, X, n, o, a, r, l, c, t.character⟩

theorem final_of_massless_averaged_index {fam : CouplingFamily} {j l K : ℕ} (lat : Energy.Lattices fam j l) (hK : 0 < K) (S : Energy.Disk fam) {C₁ : ℝ} (h0 : 0 < C₁)
    (hI : fam.lo + 4 * C₁ ≤ fam.hi) (est : PressureRatio.PressureFive S l K C₁) {Q : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂MeasureTheory.volume.restrict (Energy.cut fam h0 (Recon.room h0 hI)).I, Q n δ)
    (rest : ∀ δ ∈ (Energy.cut fam h0 (Recon.room h0 hI)).I, (∀ n, Q n δ) → ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c), Energy.Choice ((fam.tr δ).sub p c hp hc) →
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'), massless P.tr = massless (((fam.tr δ).sub p c hp hc).sub p' c' hp' hc') ∧
        ∃ op D X n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ (∃ k, AveragedRenorm X D k) ∧ ListConditions n ∧ Recon.Quarter.QuarterConditions P.R n ∧ Massless P D o ∧ TurnZero P op D X n o) : Final :=
  LatticeCharacter.final_of_massless_averaged_character lat hK S h0 hI est cond fun δ hδ hQ p c hp hc ch v => by
    obtain ⟨P, p', c', hp', hc', e, op, D, X, n, o, a, r, l, c, m, t⟩ := rest δ hδ hQ p c hp hc ch v
    exact ⟨P, p', c', hp', hc', e, op, D, X, n, o, a, r, l, c, m, t.character⟩

end IndexRoot


#print axioms IndexRoot.final_of_open_index
#print axioms IndexRoot.final_of_massless_index
#print axioms IndexRoot.final_of_open_averaged_index
#print axioms IndexRoot.final_of_massless_averaged_index
