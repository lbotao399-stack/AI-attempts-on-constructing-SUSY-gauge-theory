import ExactContacts.Recovery

/-!
# Conditional construction and mass gap

The pressure selection, bounds on the set of couplings and vacuum
realizations are those of SelectedVacua. The residual mass branch
still needs its comparison. The massless branch requires no such
estimate and has literal zero mass in the conclusion.
-/

noncomputable section
open Filter MeasureTheory GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open LatticeDag.Energy LatticeDag.Compact SelectedVacua
namespace ExactContacts

/-- Same coupling and subsequence quantifiers as NativeStages. -/
def AfterSelection {fam : CouplingFamily} (S : Disk fam) (I : Set ℝ)
    (Q : ℕ → ℝ → Prop) (A : Trajectory → Prop) :=
  ∀ δ ∈ I, (∀ n, Q n δ) → ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c),
    Energy.Choice ((fam.tr δ).sub p c hp hc) →
    VacuumLower (tr := (fam.tr δ).sub p c hp hc) (fun i N => S.w δ (p i) (c N)) →
    ∃ (p' c' : ℕ → ℕ) (hp' : StrictMono p') (hc' : StrictMono c'),
      A (((fam.tr δ).sub p c hp hc).sub p' c' hp' hc')

def AtZero (tr : Trajectory) : Prop :=
  ∃ s : Seed (massless tr), Nonempty (Setting s)

def WithMass (tr : Trajectory) : Prop :=
  ∃ t : Trajectory, massless t = massless tr ∧ ∃ (s : Seed t) (a : Setting s), a.comparison

variable {fam : CouplingFamily} {j l K : ℕ} (lat : Lattices fam j l) (hK : 0 < K)
  (S : Disk fam) {C₁ : ℝ} (h0 : 0 < C₁) (hI : fam.lo + 4 * C₁ ≤ fam.hi)
  (est : PressureRatio.PressureFive S l K C₁) {Q : ℕ → ℝ → Prop}
  (cond : ∀ n, ∀ᵐ δ ∂volume.restrict (Energy.cut fam h0 (Recon.room h0 hI)).I, Q n δ)

include lat hK est cond

theorem cover_zero
    (rest : AfterSelection S (Energy.cut fam h0 (Recon.room h0 hI)).I Q AtZero) :
    Covered S l K C₁ Q true := by
  refine cover lat hK S h0 hI est cond fun δ hδ hQ p c hp hc ch v => ?_
  obtain ⟨p',c',hp',hc',s,a⟩ := rest δ hδ hQ p c hp hc ch v
  obtain ⟨a⟩ := a
  let t := ((fam.tr δ).sub p c hp hc).sub p' c' hp' hc'
  have e : ExplicitLattice (massless t) j l :=
    ExplicitLattice.of_massless (tr' := t) rfl (((lat.explicit δ).sub hp hc).sub hp' hc')
  have cp : Energy.Choice (massless t) := choice_of_massless (tr' := t) rfl (ch.sub hp' hc')
  exact ⟨p ∘ p',c ∘ c',hp.comp hp',hc.comp hc',s.programme a.limit,
    s.auxiliary a.limit a.tests,rfl,fun _ _ _ => rfl,cp,a.family_zero e (fun _ _ => rfl) cp⟩

theorem cover_open
    (rest : AfterSelection S (Energy.cut fam h0 (Recon.room h0 hI)).I Q WithMass) :
    Covered S l K C₁ Q false := by
  refine cover lat hK S h0 hI est cond fun δ hδ hQ p c hp hc ch v => ?_
  obtain ⟨p',c',hp',hc',t,h,s,a,m⟩ := rest δ hδ hQ p c hp hc ch v
  have e : ExplicitLattice t j l :=
    ExplicitLattice.of_massless h (((lat.explicit δ).sub hp hc).sub hp' hc')
  have cp := choice_of_massless h (ch.sub hp' hc')
  exact ⟨p ∘ p',c ∘ c',hp.comp hp',hc.comp hc',s.programme a.limit,
    s.auxiliary a.limit a.tests,h,by simp,cp,a.family_open e m cp⟩

theorem existence_zero
    (rest : AfterSelection S (Energy.cut fam h0 (Recon.room h0 hI)).I Q AtZero) :
    LatticeGap.Existence :=
  (cover_zero lat hK S h0 hI est cond rest).existence

theorem final_zero
    (rest : AfterSelection S (Energy.cut fam h0 (Recon.room h0 hI)).I Q AtZero) :
    LatticeGap.FinalMassless :=
  (cover_zero lat hK S h0 hI est cond rest).massless

theorem existence_open
    (rest : AfterSelection S (Energy.cut fam h0 (Recon.room h0 hI)).I Q WithMass) :
    LatticeGap.Existence :=
  (cover_open lat hK S h0 hI est cond rest).existence

theorem final_open
    (rest : AfterSelection S (Energy.cut fam h0 (Recon.room h0 hI)).I Q WithMass) :
    LatticeGap.Final :=
  (cover_open lat hK S h0 hI est cond rest).final

end ExactContacts
