import LatticeSymm.Data

/-! Two consumers of the same reflection and naming result. The hypotheses
and limit order outside the respective data conjunctions are those of
LatticeOpen.Scalar. The two equivalences in LatticeSymm.Data apply at each
individual witness, before any existential elimination. -/

noncomputable section

open scoped BigOperators
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 LatticeDag LatticeDag.Symmetry
open LatticeDag.OneMap Recon.Quarter

open GoT GoT.Theory LatticeDag.FieldNodes
open scoped Matrix

namespace LatticeSymm


open Filter LatticeDag.BoundsSplit LatticeDag.Construct LatticeDag.NameList LatticeOpen

/-- At zero mass the second map has the same coefficients. -/
theorem final_of_massless {fam : CouplingFamily} {j l K : ℕ} (lat : Energy.Lattices fam j l) (hK : 0 < K) (S : Energy.Disk fam) {C₁ : ℝ} (h0 : 0 < C₁)
    (hI : fam.lo + 4 * C₁ ≤ fam.hi) {W : ℕ → ℕ → ℂ → ℂ} (form : Energy.Formulas S W) (est : Recon.ScalarEstimates S l K C₁) {Q : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂MeasureTheory.volume.restrict (Energy.cut fam h0 (Recon.room h0 hI)).I, Q n δ)
    (rest : ∀ δ ∈ (Energy.cut fam h0 (Recon.room h0 hI)).I, (∀ n, Q n δ) → ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c), Energy.Choice ((fam.tr δ).sub p c hp hc) →
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'), massless P.tr = massless (((fam.tr δ).sub p c hp hc).sub p' c' hp' hc') ∧
        ∃ op D X n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ (∃ k, Core X D n k) ∧ Massless P D o ∧ MasslessLeaves P op D X n o) : Final := by
  refine LatticeOpen.final_of_massless_averaged lat hK S h0 hI form est cond fun δ hδ hQ p c hp hc ch lower => ?_
  obtain ⟨P, p', c', hp', hc', e, op, D, X, n, o, a, ⟨k, u⟩, m, h⟩ := rest δ hδ hQ p c hp hc ch lower
  obtain ⟨r, li, q⟩ := (massless_iff m).mp u
  exact ⟨P, p', c', hp', hc', e, op, D, X, n, o, a, ⟨k, r⟩, li, q, m, h⟩

/-- Keep the second map's own covariance when mass can be positive. -/
theorem final_of_open {fam : CouplingFamily} {j l K : ℕ} (lat : Energy.Lattices fam j l) (hK : 0 < K) (S : Energy.Disk fam) {C₁ : ℝ} (h0 : 0 < C₁)
    (hI : fam.lo + 4 * C₁ ≤ fam.hi) {W : ℕ → ℕ → ℂ → ℂ} (form : Energy.Formulas S W) (est : Recon.ScalarEstimates S l K C₁) {Q : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂MeasureTheory.volume.restrict (Energy.cut fam h0 (Recon.room h0 hI)).I, Q n δ)
    (rest : ∀ δ ∈ (Energy.cut fam h0 (Recon.room h0 hI)).I, (∀ n, Q n δ) → ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c), Energy.Choice ((fam.tr δ).sub p c hp hc) →
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) →
      ∃ (P : Programme) (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'), massless P.tr = massless (((fam.tr δ).sub p c hp hc).sub p' c' hp' hc') ∧
        ∃ op D X n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ (∃ k, Core X D n k) ∧ OneMap.Covariant D.R ∧ OpenLeaves P op D X n o) : Final := by
  refine LatticeOpen.final_of_open_averaged lat hK S h0 hI form est cond fun δ hδ hQ p c hp hc ch lower => ?_
  obtain ⟨P, p', c', hp', hc', e, op, D, X, n, o, a, ⟨k, u⟩, d, h⟩ := rest δ hδ hQ p c hp hc ch lower
  obtain ⟨r, li, q⟩ := core_iff.mp ⟨u, d⟩
  exact ⟨P, p', c', hp', hc', e, op, D, X, n, o, a, ⟨k, r⟩, li, q, h⟩

end LatticeSymm

#print axioms LatticeSymm.final_of_massless
#print axioms LatticeSymm.final_of_open
