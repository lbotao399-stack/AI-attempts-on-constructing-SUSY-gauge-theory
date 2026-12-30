import PhysicalSector.Sequence
import PhysicalSector.Comparison

/-! Conditional reduction at the exact zero-mass regulator. No selected
sector, gap, lattice limit or nonzero continuum one-point function is
input. The physical estimates in Prices and Sources remain hypotheses. -/
noncomputable section
open Filter MeasureTheory GoT LatticeGap LatticeDag
namespace PhysicalSector

variable {fam : CouplingFamily} {u : Bare fam} {j l K : ℕ} {C₁ : ℝ}

def Supply (u : Bare fam) (x : ℝ) : Prop :=
  ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c),
    Energy.Choice ((fam.tr x).sub p c hp hc) →
    BoundsSplit.VacuumLower (tr := (fam.tr x).sub p c hp hc)
      (fun i N => u.disk.w x (p i) (c N)) →
    Sources ((fam.tr x).sub p c hp hc) (fun i N => u.disk.w x (p i) (c N))

/-- Output on the thinned interval. The first cutoff sequence
is common. Later restrictions are recorded in Obtained. -/
def Selected (u : Bare fam) (j l : ℕ) (h0 : 0 < C₁) (hI : fam.lo + C₁ < fam.hi) : Prop :=
  ∃ (c : ℕ → ℕ) (hc : StrictMono c), ∀ᵐ δ ∂volume.restrict (Energy.cut fam h0 hI).I,
    δ ∈ (Energy.cut fam h0 hI).I ∧ ∃ (p : ℕ → ℕ) (hp : StrictMono p),
      Energy.Choice ((fam.tr δ).sub p c hp hc) ∧
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc)
        (fun i N => u.disk.w δ (p i) (c N)) ∧
      Obtained ((fam.tr δ).sub p c hp hc) (fun i N => u.disk.w δ (p i) (c N)) j l

theorem from_estimates (lat : Energy.Lattices fam j l) (hK : 0 < K)
    (h0 : 0 < C₁) (hI : fam.lo + C₁ < fam.hi) (h : Prices u l K C₁)
    (a : ∀ᵐ δ ∂volume.restrict (Energy.cut fam h0 hI).I, Supply u δ) :
    Selected u j l h0 hI := by
  obtain ⟨c, hc, e⟩ := interval lat hK h0 hI h
    (Q := fun _ δ => Supply u δ) (fun _ => a)
  refine ⟨c, hc, ?_⟩
  filter_upwards [e] with δ ⟨hd, ok, p, hp, choice, lower⟩
  exact ⟨hd, p, hp, choice, lower, obtain_trajectory ((lat.explicit δ).sub hp hc) choice lower
    (ok 0 p c hp hc choice lower)⟩

variable {h0 : 0 < C₁} {hI : fam.lo + C₁ < fam.hi}

theorem Selected.ae (s : Selected u j l h0 hI) :
    ∀ᵐ δ ∂volume.restrict (Energy.cut fam h0 hI).I,
      δ ∈ (Energy.cut fam h0 hI).I ∧ Obtained (fam.tr δ) (u.disk.w δ) j l := by
  obtain ⟨c, hc, e⟩ := s
  filter_upwards [e] with δ ⟨hd, p, hp, _, _, a⟩
  exact ⟨hd, Obtained.sub a⟩

theorem Selected.one (s : Selected u j l h0 hI) :
    ∃ δ ∈ (Energy.cut fam h0 hI).I, Obtained (fam.tr δ) (u.disk.w δ) j l := by
  have ne : volume.restrict (Energy.cut fam h0 hI).I ≠ 0 := by
    simp [Measure.restrict_eq_zero, Real.volume_Icc, (Energy.cut fam h0 hI).lt]
  haveI := ae_neBot.mpr ne
  exact s.ae.exists

theorem Selected.family (s : Selected u j l h0 hI) : FinalAE := by
  refine ⟨zero_family (Energy.cut fam h0 hI), ?_⟩
  filter_upwards [s.ae] with δ hd
  obtain ⟨p, c, hp, hc, _, _, _, ht⟩ := hd.2
  obtain ⟨_, R, v, hv, _, h, _⟩ := ht.exact
  exact ⟨p, c, hp, hc, R, v, hv, h.mono fun _ a => a.good⟩

/-- This name belongs only to this conditional statement. -/
def Claim : Prop :=
  ∀ {fam : CouplingFamily} {u : Bare fam} {j l K : ℕ} {C₁ : ℝ},
    Energy.Lattices fam j l → 0 < K → ∀ (h0 : 0 < C₁) (hI : fam.lo + C₁ < fam.hi),
    Prices u l K C₁ → (∀ᵐ δ ∂volume.restrict (Energy.cut fam h0 hI).I, Supply u δ) →
    Selected u j l h0 hI ∧ FinalAE ∧ Existence ∧ FinalNonfree ∧ FinalMassless ∧ Final

theorem reduction : Claim := by
  intro fam u j l K C₁ lat hK h0 hI h a
  have s := from_estimates lat hK h0 hI h a
  obtain ⟨_, _, _, _, _, _, _, _, _, r⟩ := s.one
  exact ⟨s, s.family, r.targets⟩

#print axioms PhysicalSector.Supply
#print axioms PhysicalSector.Selected
#print axioms PhysicalSector.from_estimates
#print axioms PhysicalSector.Selected.ae
#print axioms PhysicalSector.Selected.one
#print axioms PhysicalSector.Selected.family
#print axioms PhysicalSector.Claim
#print axioms PhysicalSector.reduction
end PhysicalSector
