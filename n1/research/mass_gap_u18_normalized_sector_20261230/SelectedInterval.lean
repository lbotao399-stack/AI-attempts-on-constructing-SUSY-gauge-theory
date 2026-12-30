import PhysicalSector.SampleSupply

/-! Two alternatives for the marked measurement. A single real sample
and a modulus give a smaller interval. A bounded holomorphic function
and a moving nonzero sample can retain almost every original coupling. -/
noncomputable section
open Filter MeasureTheory Set LatticeGap LatticeDag
namespace PhysicalSector

variable {fam : CouplingFamily} {u : Bare fam} {j l K : ℕ} {C₁ : ℝ} {a b : ℝ}

theorem SelectedOn.ae {I : Set ℝ} (s : SelectedOn u j l I) :
    ∀ᵐ δ ∂volume.restrict I, δ ∈ I ∧ Obtained (fam.tr δ) (u.disk.w δ) j l := by
  obtain ⟨c, hc, e⟩ := s
  filter_upwards [e] with δ ⟨hd, p, hp, _, _, r⟩
  exact ⟨hd, Obtained.sub r⟩

theorem SelectedOn.targets (s : SelectedOn u j l (Icc a b)) (lt : a < b)
    (sub : Icc a b ⊆ fam.I) : FinalAE ∧ Existence ∧ FinalNonfree ∧ FinalMassless ∧ Final := by
  have ne : volume.restrict (Icc a b) ≠ 0 := by
    simp [Measure.restrict_eq_zero, Real.volume_Icc, lt]
  haveI := ae_neBot.mpr ne
  obtain ⟨_, _, _, _, _, _, _, _, _, ht⟩ := s.ae.exists
  refine ⟨⟨zero_family (restrict_interval fam lt sub), ?_⟩, ht.targets⟩
  filter_upwards [s.ae] with δ hd
  obtain ⟨p, c, hp, hc, _, _, _, r⟩ := hd.2
  obtain ⟨_, R, v, hv, _, h, _⟩ := r.exact
  exact ⟨p, c, hp, hc, R, v, hv, h.mono fun _ t => t.good⟩

def RealClaim : Prop :=
  ∀ {fam : CouplingFamily} {u : Bare fam} {j l K : ℕ} {C₁ : ℝ}
    {H : ℕ → ℕ → ℝ → ℝ}, Energy.Lattices fam j l → 0 < K →
    ∀ (h0 : 0 < C₁) (hI : fam.lo + C₁ < fam.hi), Prices u l K C₁ →
    RealSamples (Energy.cut fam h0 hI).I H →
    (∀ᵐ δ ∂volume.restrict (Energy.cut fam h0 hI).I, SampleSupply u H δ) →
    (∃ a b : ℝ, a < b ∧ Icc a b ⊆ (Energy.cut fam h0 hI).I ∧ SelectedOn u j l (Icc a b)) ∧
    FinalAE ∧ Existence ∧ FinalNonfree ∧ FinalMassless ∧ Final

theorem real_reduction : RealClaim := by
  intro fam u j l K C₁ H lat hK h0 hI h sample supply
  obtain ⟨a, b, lt, sub, floor⟩ := real_choice lat hK h0 hI h sample
  have obs := observed_interval lat h floor (ae_mono (Measure.restrict_mono_set volume sub) supply)
  have mem : (Energy.cut fam h0 hI).I ⊆ fam.I :=
    Icc_subset_Icc (le_add_of_nonneg_right h0.le) le_rfl
  exact ⟨⟨a, b, lt, sub, obs⟩, obs.targets lt (sub.trans mem)⟩

def SampleClaim : Prop :=
  ∀ {fam : CouplingFamily} {u : Bare fam} {j l K : ℕ} {C₁ : ℝ}
    {F : ℕ → ℕ → ℂ → ℂ}, Energy.Lattices fam j l → 0 < K →
    ∀ (h0 : 0 < C₁) (hI : fam.lo + C₁ < fam.hi), Prices u l K C₁ →
    Samples u.R F →
    (∀ᵐ δ ∂volume.restrict (Energy.cut fam h0 hI).I,
      SampleSupply u (fun i N x => ‖F i N x‖) δ) →
    Selected u j l h0 hI ∧ FinalAE ∧ Existence ∧ FinalNonfree ∧ FinalMassless ∧ Final

theorem sample_reduction : SampleClaim := by
  intro fam u j l K C₁ F lat hK h0 hI h sample supply
  have floor := sample_choice lat hK h0 hI h sample
  have obs := observed_interval lat h floor supply
  exact ⟨obs, obs.targets hI (Icc_subset_Icc (le_add_of_nonneg_right h0.le) le_rfl)⟩

#print axioms PhysicalSector.SelectedOn.ae
#print axioms PhysicalSector.SelectedOn.targets
#print axioms PhysicalSector.RealClaim
#print axioms PhysicalSector.real_reduction
#print axioms PhysicalSector.SampleClaim
#print axioms PhysicalSector.sample_reduction
end PhysicalSector
