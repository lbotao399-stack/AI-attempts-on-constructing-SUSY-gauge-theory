import PhysicalSector.SampleChoice
import PhysicalSector.Intervals

/-! Keep a nondegenerate subinterval of the energy interval. The sample,
its lattice and its location are allowed to vary with the cutoff. -/
noncomputable section
open Filter Set MeasureTheory LatticeGap LatticeDag LatticeDag.Energy
namespace PhysicalSector

variable {fam : CouplingFamily} {j l K : ℕ} {C₁ : ℝ} {u : Bare fam}
    {H : ℕ → ℕ → ℝ → ℝ} {a b : ℝ}

/-- A successful lattice only needs one signed observation and a bound
on the variation in the real coupling. -/
def RealReadings (I : Set ℝ) (H : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∃ d > (0 : ℝ), ∃ C > (0 : ℝ), ∀ m : ℕ, ∃ J : Finset ℕ, (∀ i ∈ J, m ≤ i) ∧
    ∀ᶠ N in atTop, ∃ i ∈ J, (∃ x ∈ I, d ≤ H i N x) ∧
      (∀ x ∈ I, DifferentiableAt ℝ (H i N) x) ∧ ∀ x ∈ I, ‖deriv (H i N) x‖ ≤ C

theorem RealReadings.samples (h : RealReadings (Icc a b) H) :
    RealSamples (Icc a b) H := by
  obtain ⟨d, hd, C, hC, w⟩ := h
  refine ⟨d/2, half_pos hd, (d/2)/C, div_pos (half_pos hd) hC, fun m => ?_⟩
  obtain ⟨J, later, big⟩ := w m
  refine ⟨J, later, ?_⟩
  filter_upwards [big] with N ⟨i, hi, ⟨x, hx, low⟩, diff, bound⟩
  refine ⟨i, hi, x, hx, fun y hy near => ?_⟩
  have le := Convex.norm_image_sub_le_of_norm_deriv_le diff bound (convex_Icc a b) hx hy
  rw [dist_eq_norm, lt_div_iff₀ hC, mul_comm] at near
  rw [Real.norm_eq_abs] at le
  linarith [(abs_le.mp le).1]

theorem real_choice (lat : Lattices fam j l) (hK : 0 < K) (h0 : 0 < C₁)
    (hI : fam.lo + C₁ < fam.hi) (h : Prices u l K C₁)
    (sample : RealSamples (cut fam h0 hI).I H) :
    ∃ d e : ℝ, d < e ∧ Icc d e ⊆ (cut fam h0 hI).I ∧ FloorChoice u H (Icc d e) := by
  obtain ⟨B, eq, leaves⟩ := familyLeaves_of_core u.disk h0 hI (core lat hK h0 h)
    (fun g β _ => (magnetic_positive g β).le) Recon.analyticMoment Recon.familyAnalysis
  obtain ⟨d, e, de, sub, p, r, hp, hr, b, hb, ok⟩ := real_interval hI sample B.mono
  refine ⟨d, e, de, sub, combined_choice eq leaves hp hr measurableSet_Icc sub ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with δ hδ
  exact ⟨b, hb, Eventually.of_forall fun i =>
    (eventually_ge_atTop i).mono fun N hN => ok i N hN δ hδ⟩

/-- No recentering of the bare family. -/
def restrict_interval (fam : CouplingFamily) (lt : a < b) (sub : Icc a b ⊆ fam.I) :
    CouplingFamily where
  lo := a
  hi := b
  lt := lt
  tr := fam.tr
  a_common := fam.a_common
  side_common := fam.side_common
  rate := by
    obtain ⟨c, hc, C, H⟩ := fam.rate
    exact ⟨c, hc, C, fun i N x hx y hy => H i N x (sub hx) y (sub hy)⟩

#print axioms PhysicalSector.RealReadings
#print axioms PhysicalSector.RealReadings.samples
#print axioms PhysicalSector.real_choice
#print axioms PhysicalSector.restrict_interval
end PhysicalSector
