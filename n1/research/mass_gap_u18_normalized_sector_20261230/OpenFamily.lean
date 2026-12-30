import PhysicalSector.OpenTrajectory
import LatticeOpen.Weaker

/-! The first cutoff map is fixed before the almost-everywhere choice
of coupling. Only the further restrictions may depend on the coupling. -/
noncomputable section
open MeasureTheory GoT LatticeGap LatticeDag
namespace PhysicalSector

variable {fam : CouplingFamily} {j l K : ℕ} {C₁ : ℝ} {S : Energy.Disk fam}
    {h0 : 0 < C₁} {hI : fam.lo + C₁ < fam.hi}

def FromFamily (S : Energy.Disk fam) (j l : ℕ) (h0 : 0 < C₁)
    (hI : fam.lo + C₁ < fam.hi) : Prop :=
  ∃ (c : ℕ → ℕ) (hc : StrictMono c), ∀ᵐ δ ∂volume.restrict (Energy.cut fam h0 hI).I,
    δ ∈ (Energy.cut fam h0 hI).I ∧ ∃ (p : ℕ → ℕ) (hp : StrictMono p),
      Energy.Choice ((fam.tr δ).sub p c hp hc) ∧
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc)
        (fun i N => S.w δ (p i) (c N)) ∧
      OnLattices ((fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) j l

theorem FromFamily.ae (r : FromFamily S j l h0 hI) :
    ∀ᵐ δ ∂volume.restrict (Energy.cut fam h0 hI).I,
      δ ∈ (Energy.cut fam h0 hI).I ∧ OnLattices (fam.tr δ) (S.w δ) j l := by
  obtain ⟨c, hc, e⟩ := r
  filter_upwards [e] with δ ⟨hd, p, hp, _, _, a⟩
  exact ⟨hd, OnLattices.sub a⟩

theorem FromFamily.targets (r : FromFamily S j l h0 hI) :
    FinalAE ∧ Existence ∧ FinalMassless ∧ Final := by
  constructor
  · refine ⟨zero_family (Energy.cut fam h0 hI), ?_⟩
    filter_upwards [r.ae] with δ hd
    obtain ⟨p, c, hp, hc, _, _, _, ht⟩ := hd.2
    obtain ⟨_, R, v, _, hv, _, h, _⟩ := ht.exact
    exact ⟨p, c, hp, hc, R, v, hv, h.mono fun _ a => a.good⟩
  have ne : volume.restrict (Energy.cut fam h0 hI).I ≠ 0 := by
    simp [Measure.restrict_eq_zero, Real.volume_Icc, (Energy.cut fam h0 hI).lt]
  haveI := ae_neBot.mpr ne
  obtain ⟨_, _, _, _, _, _, _, _, _, t⟩ := r.ae.exists
  exact t.targets

theorem from_family (lat : Energy.Lattices fam j l) (hK : 0 < K) (S : Energy.Disk fam)
    (h0 : 0 < C₁) (hI : fam.lo + C₁ < fam.hi) {W : ℕ → ℕ → ℂ → ℂ}
    (form : Energy.Formulas S W) (est : Energy.FamilyEstimates S l K C₁) {Q : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂volume.restrict (Energy.cut fam h0 hI).I, Q n δ)
    (rest : ∀ δ ∈ (Energy.cut fam h0 hI).I, (∀ n, Q n δ) →
      ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c),
        Energy.Choice ((fam.tr δ).sub p c hp hc) →
        BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc)
          (fun i N => S.w δ (p i) (c N)) → ProgrammeData ((fam.tr δ).sub p c hp hc)) :
    FromFamily S j l h0 hI := by
  obtain ⟨B, eq, leaves⟩ := Energy.familyLeaves_of_core S h0 hI
    (est.core lat hK form Recon.partitionHolomorphic)
    Recon.fluxNonneg Recon.analyticMoment Recon.familyAnalysis
  have e : ∀ᵐ δ ∂volume.restrict (Energy.cut fam h0 hI).I,
      δ ∈ (Energy.cut fam h0 hI).I ∧ (∀ n, Q n δ) ∧
      ∃ (p : ℕ → ℕ) (hp : StrictMono p),
        Energy.Choice ((fam.tr δ).sub p B.c hp B.mono) ∧
        BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p B.c hp B.mono)
          (fun i N => S.w δ (p i) (B.c N)) := by
    rw [← eq]
    exact choices leaves cond
  refine ⟨B.c, B.mono, ?_⟩
  filter_upwards [e] with δ ⟨hd, ok, p, hp, ch, lower⟩
  exact ⟨hd, p, hp, ch, lower, on_lattices ((lat.explicit δ).sub hp B.mono)
    ch lower (rest δ hd ok p B.c hp B.mono ch lower)⟩

#print axioms PhysicalSector.FromFamily
#print axioms PhysicalSector.FromFamily.ae
#print axioms PhysicalSector.FromFamily.targets
#print axioms PhysicalSector.from_family
end PhysicalSector
