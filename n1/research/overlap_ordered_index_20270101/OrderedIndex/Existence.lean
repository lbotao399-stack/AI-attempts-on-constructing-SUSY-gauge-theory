import OrderedIndex.Compare
import LatticeCharacter.Existence

/-! The four construction consumers of LatticeCharacter with the signed source bound. All physical data and distinguished selections are retained. -/

noncomputable section
open Filter Topology Function GoT LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Split LatticeDag.ChargeWitness
namespace OrderedIndex

open PressureRatio

open MagneticVacuum

open MeasureTheory LatticeDag.Compact
open LatticeGap LatticeDag LatticeDag.Energy

open GoT GoT.Theory LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Split
open LatticeDag.NameList LatticeDag.Construct LatticeOpen

theorem existence_of_open_index {fam : CouplingFamily} {j l K : ℕ} (lat : Energy.Lattices fam j l) (hK : 0 < K) (S : Energy.Disk fam) {C₁ : ℝ} (h0 : 0 < C₁)
    (hI : fam.lo + 4 * C₁ ≤ fam.hi) (est : PressureRatio.PressureFive S l K C₁) {Q : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂MeasureTheory.volume.restrict (Energy.cut fam h0 (Recon.room h0 hI)).I, Q n δ)
    (rest : ∀ δ ∈ (Energy.cut fam h0 (Recon.room h0 hI)).I, (∀ n, Q n δ) → ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c), Energy.Choice ((fam.tr δ).sub p c hp hc) →
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'), massless P.tr = massless (((fam.tr δ).sub p c hp hc).sub p' c' hp' hc') ∧
        ∃ op D X n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ OneMap.Renorm X D ∧ ListConditions n ∧ Recon.Quarter.QuarterConditions P.R n ∧ IndexOpen P op D X n o) : LatticeGap.Existence := by
  apply LatticeCharacter.existence_of_open_character lat hK S h0 hI est cond
  intro δ hδ hQ p c hp hc ch lower
  obtain ⟨P, p', c', hp', hc', e, op, D, X, n, o, a, r, li, q, h⟩ := rest δ hδ hQ p c hp hc ch lower
  exact ⟨P, p', c', hp', hc', e, op, D, X, n, o, a, r, li, q, h.character⟩

theorem existence_of_massless_index {fam : CouplingFamily} {j l K : ℕ} (lat : Energy.Lattices fam j l) (hK : 0 < K) (S : Energy.Disk fam) {C₁ : ℝ} (h0 : 0 < C₁)
    (hI : fam.lo + 4 * C₁ ≤ fam.hi) (est : PressureRatio.PressureFive S l K C₁) {Q : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂MeasureTheory.volume.restrict (Energy.cut fam h0 (Recon.room h0 hI)).I, Q n δ)
    (rest : ∀ δ ∈ (Energy.cut fam h0 (Recon.room h0 hI)).I, (∀ n, Q n δ) → ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c), Energy.Choice ((fam.tr δ).sub p c hp hc) →
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'), massless P.tr = massless (((fam.tr δ).sub p c hp hc).sub p' c' hp' hc') ∧
        ∃ op D X n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ OneMap.Renorm X D ∧ ListConditions n ∧ Recon.Quarter.QuarterConditions P.R n ∧ Massless P D o ∧ IndexZero P op D X n o) : LatticeGap.Existence := by
  apply LatticeCharacter.existence_of_massless_character lat hK S h0 hI est cond
  intro δ hδ hQ p c hp hc ch lower
  obtain ⟨P, p', c', hp', hc', e, op, D, X, n, o, a, r, li, q, m, h⟩ := rest δ hδ hQ p c hp hc ch lower
  exact ⟨P, p', c', hp', hc', e, op, D, X, n, o, a, r, li, q, m, h.character⟩

theorem existence_of_open_averaged_index {fam : CouplingFamily} {j l K : ℕ} (lat : Energy.Lattices fam j l) (hK : 0 < K) (S : Energy.Disk fam) {C₁ : ℝ} (h0 : 0 < C₁)
    (hI : fam.lo + 4 * C₁ ≤ fam.hi) (est : PressureRatio.PressureFive S l K C₁) {Q : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂MeasureTheory.volume.restrict (Energy.cut fam h0 (Recon.room h0 hI)).I, Q n δ)
    (rest : ∀ δ ∈ (Energy.cut fam h0 (Recon.room h0 hI)).I, (∀ n, Q n δ) → ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c), Energy.Choice ((fam.tr δ).sub p c hp hc) →
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'), massless P.tr = massless (((fam.tr δ).sub p c hp hc).sub p' c' hp' hc') ∧
        ∃ op D X n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ (∃ k, AveragedRenorm X D k) ∧ ListConditions n ∧ Recon.Quarter.QuarterConditions P.R n ∧ IndexOpen P op D X n o) : LatticeGap.Existence := by
  apply LatticeCharacter.existence_of_open_averaged_character lat hK S h0 hI est cond
  intro δ hδ hQ p c hp hc ch lower
  obtain ⟨P, p', c', hp', hc', e, op, D, X, n, o, a, r, li, q, h⟩ := rest δ hδ hQ p c hp hc ch lower
  exact ⟨P, p', c', hp', hc', e, op, D, X, n, o, a, r, li, q, h.character⟩

theorem existence_of_massless_averaged_index {fam : CouplingFamily} {j l K : ℕ} (lat : Energy.Lattices fam j l) (hK : 0 < K) (S : Energy.Disk fam) {C₁ : ℝ} (h0 : 0 < C₁)
    (hI : fam.lo + 4 * C₁ ≤ fam.hi) (est : PressureRatio.PressureFive S l K C₁) {Q : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂MeasureTheory.volume.restrict (Energy.cut fam h0 (Recon.room h0 hI)).I, Q n δ)
    (rest : ∀ δ ∈ (Energy.cut fam h0 (Recon.room h0 hI)).I, (∀ n, Q n δ) → ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c), Energy.Choice ((fam.tr δ).sub p c hp hc) →
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'), massless P.tr = massless (((fam.tr δ).sub p c hp hc).sub p' c' hp' hc') ∧
        ∃ op D X n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ (∃ k, AveragedRenorm X D k) ∧ ListConditions n ∧ Recon.Quarter.QuarterConditions P.R n ∧ Massless P D o ∧ IndexZero P op D X n o) : LatticeGap.Existence := by
  apply LatticeCharacter.existence_of_massless_averaged_character lat hK S h0 hI est cond
  intro δ hδ hQ p c hp hc ch lower
  obtain ⟨P, p', c', hp', hc', e, op, D, X, n, o, a, r, li, q, m, h⟩ := rest δ hδ hQ p c hp hc ch lower
  exact ⟨P, p', c', hp', hc', e, op, D, X, n, o, a, r, li, q, m, h.character⟩

end OrderedIndex


#print axioms OrderedIndex.existence_of_open_index
#print axioms OrderedIndex.existence_of_massless_index
#print axioms OrderedIndex.existence_of_open_averaged_index
#print axioms OrderedIndex.existence_of_massless_averaged_index
