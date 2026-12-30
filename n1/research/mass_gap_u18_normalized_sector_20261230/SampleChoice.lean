import PhysicalSector.Floors
import PhysicalSector.Retain

/-! The same increasing period and cutoff restrictions work for the
marked measurement, the energy and the lower bound on the A vacuum. -/
noncomputable section
open Filter Set MeasureTheory LatticeGap LatticeDag LatticeDag.Energy
namespace PhysicalSector

variable {fam : CouplingFamily} {j l K : ℕ} {C₁ : ℝ} {u : Bare fam}
    {H : ℕ → ℕ → ℝ → ℝ}

def FloorChoice (u : Bare fam) (H : ℕ → ℕ → ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∃ (c : ℕ → ℕ) (hc : StrictMono c), ∀ᵐ δ ∂volume.restrict I,
    δ ∈ I ∧ ∃ (p : ℕ → ℕ) (hp : StrictMono p),
      Choice ((fam.tr δ).sub p c hp hc) ∧
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc)
        (fun i N => u.disk.w δ (p i) (c N)) ∧
      ∃ b > (0 : ℝ), ∀ᶠ i in atTop, ∀ᶠ N in atTop, b ≤ H (p i) (c N) δ

theorem combined_choice {h0 : 0 < C₁} {hI : fam.lo + C₁ < fam.hi}
    {B : Boxes (cut fam h0 hI)} (eq : B.w = u.disk.w) (leaves : FamilyLeaves B)
    {p r : ℕ → ℕ} (hp : StrictMono p) (hr : StrictMono r)
    {I : Set ℝ} (hi : MeasurableSet I) (sub : I ⊆ (cut fam h0 hI).I)
    (low : ∀ᵐ (δ : ℝ) ∂volume.restrict I, ∃ b > (0 : ℝ), ∀ᶠ i in atTop, ∀ᶠ N in atTop,
      b ≤ H (p i) (B.c (r N)) δ) :
    FloorChoice u H I := by
  have v := retain_choice leaves hp hr
  rw [eq] at v
  refine ⟨B.c ∘ r, B.mono.comp hr, ?_⟩
  filter_upwards [ae_restrict_mem hi, ae_mono (Measure.restrict_mono_set volume sub) v, low]
    with δ m ⟨_, q, hq, e, vac⟩ ⟨b, hb, ok⟩
  exact ⟨m, p ∘ q, hp.comp hq, e, vac, b, hb, hq.tendsto_atTop.eventually ok⟩

theorem sample_choice {F : ℕ → ℕ → ℂ → ℂ} (lat : Lattices fam j l) (hK : 0 < K) (h0 : 0 < C₁)
    (hI : fam.lo + C₁ < fam.hi) (h : Prices u l K C₁) (sample : Samples u.R F) :
    FloorChoice u (fun i N x => ‖F i N x‖) (cut fam h0 hI).I := by
  obtain ⟨B, eq, leaves⟩ := familyLeaves_of_core u.disk h0 hI (core lat hK h0 h)
    (fun g β _ => (magnetic_positive g β).le) Recon.analyticMoment Recon.familyAnalysis
  have sub (x : ℝ) (hx : x ∈ Icc (fam.lo + C₁) fam.hi) :
      (x : ℂ) ∈ Metric.ball (0 : ℂ) u.R := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ((add_nonneg u.lo h0.le).trans hx.1)]
    exact hx.2.trans_lt (u.hi.trans_lt (by linarith [u.pos]))
  obtain ⟨p, r, hp, hr, price⟩ := samples_compact u.pos sample B.mono sub
  exact combined_choice (H := fun i N x => ‖F i N x‖) eq leaves hp hr measurableSet_Icc (Subset.refl _) (price.ae measurableSet_Icc)

#print axioms PhysicalSector.FloorChoice
#print axioms PhysicalSector.combined_choice
#print axioms PhysicalSector.sample_choice
end PhysicalSector
