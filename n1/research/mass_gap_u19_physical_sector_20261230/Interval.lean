import PhysicalSector.Shift
import PhysicalSector.Couplings
import Recon.Proof.AnalyticMoment
import Recon.Proof.FamilyAnalysis

/-! The same complex scalar in both integrals, followed by one cutoff
sequence before almost every real coupling is considered. -/
noncomputable section
open Filter MeasureTheory Set LatticeGap LatticeDag LatticeDag.Energy
namespace PhysicalSector

variable {fam : CouplingFamily} {j l K : ℕ} {C₁ : ℝ}

/-- The input bounds in physical volume. The two comparisons in shift
involve the actual bare numbers at the two endpoints only. -/
structure Prices (u : Bare fam) (l K : ℕ) (C₁ : ℝ) : Prop where
  bound : PartitionBound u.disk
  point : OnePoint u.disk
  rate : CouplingRate u.disk
  shift : ∀ i N, ∀ x ∈ Icc (fam.lo + C₁) fam.hi,
    (fam.tr (x-C₁)).β i (N+K) ≤ (fam.tr x).β (i+l*K) N ∧
    (fam.tr x).β (i+l*K) N ≤ (fam.tr x).β i (N+K)
  growth : EnergyGrowth u.disk
  sign : EnergyNonneg u.disk
  small : ∀ i < l * K, ∀ x ∈ fam.I, ∃ b > 0, ∀ᶠ N in atTop,
    b ≤ Real.exp (-u.disk.w x i N) * ZP fam x i N
  twist : ∃ D ⊆ fam.I, fam.I ⊆ closure D ∧
    ∀ i, ∀ x ∈ D, ∀ ε > 0, ∀ᶠ N in atTop,
      Real.exp (-u.disk.w x i N) * ZP fam x i N ≤
        Real.exp (-u.disk.w x i N) * ZA fam x i N + ε

variable {u : Bare fam}

theorem core (lat : Lattices fam j l) (hK : 0 < K) (h0 : 0 < C₁) (h : Prices u l K C₁) :
    CoreLeaves u.disk (l*K) K C₁ := by
  obtain ⟨_, sub, dense, twist⟩ := h.twist
  exact family_estimates lat hK u.formulas h.bound h.point h.rate
    ((shift_iff u h.rate h0).mpr h.shift) h.growth h.sign h.small sub dense twist

theorem interval (lat : Lattices fam j l) (hK : 0 < K) (h0 : 0 < C₁) (hI : fam.lo + C₁ < fam.hi)
    (h : Prices u l K C₁) {Q : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ δ ∂volume.restrict (cut fam h0 hI).I, Q n δ) :
    ∃ (c : ℕ → ℕ) (hc : StrictMono c), ∀ᵐ δ ∂volume.restrict (cut fam h0 hI).I,
      δ ∈ (cut fam h0 hI).I ∧ (∀ n, Q n δ) ∧ ∃ (p : ℕ → ℕ) (hp : StrictMono p),
      Choice ((fam.tr δ).sub p c hp hc) ∧
      BoundsSplit.VacuumLower (tr := (fam.tr δ).sub p c hp hc)
        (fun i N => u.disk.w δ (p i) (c N)) := by
  obtain ⟨B, eq, leaves⟩ := familyLeaves_of_core u.disk h0 hI (core lat hK h0 h)
    (fun g β _ => (magnetic_positive g β).le) Recon.analyticMoment Recon.familyAnalysis
  refine ⟨B.c, B.mono, ?_⟩
  rw [← eq]
  exact choices leaves cond

/-- The massless family keeps all periods, bare numbers and physical
spacings. Its interval is unchanged. -/
def zero_family (fam : CouplingFamily) : CouplingFamily where
  lo := fam.lo
  hi := fam.hi
  lt := fam.lt
  tr x := BoundsSplit.massless (fam.tr x)
  a_common := fam.a_common
  side_common := fam.side_common
  rate := fam.rate

theorem zero_mass (fam : CouplingFamily) (x : ℝ) : ((zero_family fam).tr x).Massless :=
  fun _ _ => rfl

#print axioms PhysicalSector.Prices
#print axioms PhysicalSector.core
#print axioms PhysicalSector.interval
#print axioms PhysicalSector.zero_family
#print axioms PhysicalSector.zero_mass
end PhysicalSector
