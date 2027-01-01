import ExactContacts.Simultaneous

/-!
# Conditional implications for the original lattice conjecture

The two predicates below ask for the measured data only on the
further selected family, with unchanged pressure quantifiers.
-/

noncomputable section
open Filter MeasureTheory GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open LatticeDag.Energy LatticeDag.Compact SelectedVacua
namespace ExactContacts


def FromTests (tr : Trajectory) : Prop :=
  ∃ s : Seed (massless tr), ∃ l o p r j, s.asks l o p r j

def FromTestsWithMass (tr : Trajectory) : Prop :=
  ∃ t : Trajectory, massless t = massless tr ∧
    ∃ s : Seed t, ∃ l o p r j, ∃ h : s.asks l o p r j, (s.setting l o p r j h).comparison

theorem FromTests.zero {tr : Trajectory} : FromTests tr → AtZero tr := by
  rintro ⟨s,l,o,p,r,j,h⟩
  exact ⟨s.derived,⟨s.setting l o p r j h⟩⟩

theorem FromTestsWithMass.opened {tr : Trajectory} : FromTestsWithMass tr → WithMass tr := by
  rintro ⟨t,e,s,l,o,p,r,j,h,m⟩
  exact ⟨t,e,s.derived,s.setting l o p r j h,m⟩

theorem AfterSelection.mono {fam : CouplingFamily} {S : Disk fam} {I : Set ℝ}
    {Q : ℕ → ℝ → Prop} {A B : Trajectory → Prop}
    (e : AfterSelection S I Q A) (g : ∀ t, A t → B t) : AfterSelection S I Q B := by
  intro δ d h p c hp hc y u
  obtain ⟨p',c',hp',hc',a⟩ := e δ d h p c hp hc y u
  exact ⟨p',c',hp',hc',g _ a⟩

variable {fam : CouplingFamily} {j l K : ℕ} (lat : Lattices fam j l) (hK : 0 < K)
  (S : Disk fam) {C₁ : ℝ} (h0 : 0 < C₁) (hI : fam.lo + 4 * C₁ ≤ fam.hi)
  (est : PressureRatio.PressureFive S l K C₁) {Q : ℕ → ℝ → Prop}
  (cond : ∀ n, ∀ᵐ δ ∂volume.restrict (Energy.cut fam h0 (Recon.room h0 hI)).I, Q n δ)

include lat hK est cond

theorem derived_massless
    (rest : AfterSelection S (Energy.cut fam h0 (Recon.room h0 hI)).I Q FromTests) :
    LatticeGap.Existence ∧ LatticeGap.FinalMassless := by
  have c := cover_zero lat hK S h0 hI est cond (rest.mono fun _ => FromTests.zero)
  exact ⟨c.existence,c.massless⟩

theorem derived_open
    (rest : AfterSelection S (Energy.cut fam h0 (Recon.room h0 hI)).I Q FromTestsWithMass) :
    LatticeGap.Existence ∧ LatticeGap.Final := by
  have c := cover_open lat hK S h0 hI est cond (rest.mono fun _ => FromTestsWithMass.opened)
  exact ⟨c.existence,c.final⟩

end ExactContacts
