import SectorGap.ZeroRead
import SectorGap.AllLower

/-!
# A family criterion with no prescribed subtraction

On each finite box use the original two complex functions, the
zeros with multiplicities, the real ratio and the physical coupling.
An existential choice of the root lists is harmless. Every list is
shown separately to give the same tests for its constructed scalar.
-/

noncomputable section
open Filter Metric LatticeGap LatticeDag.Energy
namespace SectorGap.ZeroGrid
open EnergyGrid FromMoments

variable {fam : CouplingFamily} {d : Drive fam} (L : Listing d)

def Drive.Rate (d : Drive fam) : Prop :=
  ∃ M : ℝ, ∀ i N, ∀ z ∈ ball (0:ℂ) d.R, ‖deriv (d.b i N) z‖ ≤ M

def Listing.Small (k : ℕ) : Prop :=
  ∀ i < k, ∀ x ∈ fam.I, ∃ b > 0, ∀ᶠ N in atTop, b ≤ L.sizeP i N x

def Listing.Twist : Prop :=
  ∀ i, VanishesAbove (fun N k => (L.read i N k).p - (L.read i N k).a)

def Listing.Compare (i : ℕ) (η s M : ℝ) : Prop :=
  VanishesAbove (fun N k => residual fam.lo fam.hi (vol fam i) η s M (L.read i N k))

structure Listing.Checks : Prop where
  twist : L.Twist
  growth : ∀ η > 0, ∃ M > 0, ∀ i, L.Compare i η 1 M ∧ L.Compare i η (-1) M
  sign : ∀ ε > 0, ∀ᶠ i in atTop, L.Compare i 1 (-1) ε

structure Listing.Base (l K : ℕ) (C : ℝ) : Prop where
  count : L.Count
  relative : L.Relative
  small : L.Small (l*K)
  rate : d.Rate
  shift : LatticeOpen.ShiftBounds fam l K C

def Inputs (d : Drive fam) (l K : ℕ) (C : ℝ) : Prop :=
  ∃ L : Listing d, L.Base l K C ∧ L.Checks

theorem Listing.rate_iff : d.Rate ↔ CouplingRate L.scalar.disk :=
  ⟨fun ⟨M,m⟩ => ⟨M,fun i N => ⟨(d.hol i N).mono d.sub,m i N⟩⟩,
    fun ⟨M,m⟩ => ⟨M,fun i N => (m i N).2⟩⟩

theorem Listing.small_iff (k : ℕ) : L.Small k ↔ LatticeOpen.SmallEach L.scalar.disk k := by
  have eq (i : ℕ) {x : ℝ} (hx : x ∈ fam.I) (N : ℕ) :
      L.sizeP i N x = Real.exp (-L.scalar.disk.w x i N) * ZP fam x i N :=
    (L.magnetic_real hx i N).symm.trans (p_eq L.scalar.disk hx i N)
  constructor
  · intro h i hi x hx
    simpa only [← eq i hx] using h i hi x hx
  · intro h i hi x hx
    simpa only [eq i hx] using h i hi x hx

theorem Listing.checks_iff : L.Checks ↔ Tests L.scalar.disk := by
  have tw : L.Twist ↔ EnergyGrid.Twist L.scalar.disk :=
    forall_congr' fun i => L.statistic i (fun r => r.p-r.a)
  have c (i : ℕ) (η s M : ℝ) : L.Compare i η s M ↔ Test L.scalar.disk i η s M :=
    L.statistic i (residual fam.lo fam.hi (vol fam i) η s M)
  constructor
  · intro h
    refine ⟨tw.mp h.twist,?_,?_⟩
    · intro η hη
      obtain ⟨M,pos,t⟩ := h.growth η hη
      exact ⟨M,pos,fun i => ⟨(c i η 1 M).mp (t i).1,(c i η (-1) M).mp (t i).2⟩⟩
    · intro ε hε
      filter_upwards [h.sign ε hε] with i hi
      exact (c i 1 (-1) ε).mp hi
  · intro h
    refine ⟨tw.mpr h.twist,?_,?_⟩
    · intro η hη
      obtain ⟨M,pos,t⟩ := h.magnitude η hη
      exact ⟨M,pos,fun i => ⟨(c i η 1 M).mpr (t i).1,(c i η (-1) M).mpr (t i).2⟩⟩
    · intro ε hε
      filter_upwards [h.lower ε hε] with i hi
      exact (c i 1 (-1) ε).mpr hi

theorem Listing.local_iff {l K : ℕ} {C : ℝ} :
    (L.Base l K C ∧ L.Checks) ↔ Local L.scalar.disk l K C := by
  refine ⟨fun ⟨s,t⟩ => ⟨L.relative_iff.mp s.relative,L.count_iff.mp s.count,
    (L.small_iff _).mp s.small,L.rate_iff.mp s.rate,s.shift,L.checks_iff.mp t⟩,fun h => ?_⟩
  exact ⟨⟨L.count_iff.mpr h.point,L.relative_iff.mpr h.bound,(L.small_iff _).mpr h.small,
    L.rate_iff.mpr h.coupling,h.shift⟩,L.checks_iff.mpr h.tests⟩

theorem Listing.family_iff {l K : ℕ} {C : ℝ} (h₀ : 0 < C) (flux : FluxNonneg) :
    (L.Base l K C ∧ L.Checks) ↔ FamilyEstimates L.scalar.disk l K C :=
  L.local_iff.trans (EnergyGrid.family_iff L.scalar.formulas h₀ Recon.partitionHolomorphic flux)

end SectorGap.ZeroGrid

#print axioms SectorGap.ZeroGrid.Listing.rate_iff
#print axioms SectorGap.ZeroGrid.Listing.small_iff
#print axioms SectorGap.ZeroGrid.Listing.checks_iff
#print axioms SectorGap.ZeroGrid.Listing.local_iff
#print axioms SectorGap.ZeroGrid.Listing.family_iff
