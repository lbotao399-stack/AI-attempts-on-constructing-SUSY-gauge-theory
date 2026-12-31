import SectorGap.DiskMesh

/-!
# Family estimates before selection, entirely in terms of the two laws

The data are the prescribed trajectory and common scalar. At a fixed
box, cutoff and coupling, only finite lists from β = 0 enter the tests.
The bare coupling and the scalar themselves are still analytic inputs.
-/

noncomputable section
open Filter Topology LatticeGap LatticeDag.Energy
namespace SectorGap.FromMoments
open EnergyGrid

variable {fam : CouplingFamily} (u : PhysicalSector.Bare fam)

def Rate : Prop :=
  ∃ C : ℝ, ∀ i N, DifferentiableOn ℂ (u.b i N) (Metric.ball 0 u.R) ∧
    ∀ z ∈ Metric.ball (0:ℂ) u.R, ‖deriv (u.b i N) z‖ ≤ C

def AtCell (i : ℕ) (η s C : ℝ) : Prop :=
  VanishesAbove (fun N k => residual fam.lo fam.hi (vol fam i) η s C (readCell u i N k))

structure Checks : Prop where
  twist : ∀ i, VanishesAbove (fun N k => (readCell u i N k).p - (readCell u i N k).a)
  magnitude : ∀ η > 0, ∃ C > 0, ∀ i, AtCell u i η 1 C ∧ AtCell u i η (-1) C
  lower : ∀ ε > 0, ∀ᶠ i in atTop, AtCell u i 1 (-1) ε

structure Inputs (l K : ℕ) (C : ℝ) : Prop where
  bound : Bound u
  point : Anchor u
  small : Small u (l*K)
  rate : Rate u
  shift : LatticeOpen.ShiftBounds fam l K C
  checks : Checks u

theorem checks_iff (size : PartitionSize u.disk) (rate : CouplingRate u.disk) :
    Checks u ↔ Tests u.disk := by
  have tw (i : ℕ) := statistic u size rate i (fun r => r.p-r.a) (fun _ _ h => h.p.sub h.a)
  have e (i : ℕ) {η : ℝ} (hη : 0 < η) (s C : ℝ) :
      AtCell u i η s C ↔ Test u.disk i η s C :=
    statistic u size rate i (residual fam.lo fam.hi (vol fam i) η s C)
      (fun t _ h => residual_limit (t := t) (vol_pos fam i) hη h.x h.a h.p h.z)
  constructor
  · intro h
    refine ⟨fun i => (tw i).mp (h.twist i),?_,?_⟩
    · intro η hη
      obtain ⟨C,hC,t⟩ := h.magnitude η hη
      exact ⟨C,hC,fun i => ⟨(e i hη 1 C).mp (t i).1,(e i hη (-1) C).mp (t i).2⟩⟩
    · intro ε hε
      filter_upwards [h.lower ε hε] with i t
      exact (e i one_pos (-1) ε).mp t
  · intro h
    refine ⟨fun i => (tw i).mpr (h.twist i),?_,?_⟩
    · intro η hη
      obtain ⟨C,hC,t⟩ := h.magnitude η hη
      exact ⟨C,hC,fun i => ⟨(e i hη 1 C).mpr (t i).1,(e i hη (-1) C).mpr (t i).2⟩⟩
    · intro ε hε
      filter_upwards [h.lower ε hε] with i t
      exact (e i one_pos (-1) ε).mpr t

theorem grid_iff {l K : ℕ} {C : ℝ} (hol : PartitionHolomorphic) :
    Inputs u l K C ↔ Local u.disk l K C := by
  constructor
  · intro h
    have bound := (bound_iff u).mp h.bound
    have size := partitionSize u.formulas hol h.rate bound
    exact ⟨bound,(anchor_iff u).mp h.point,(small_iff u _).mp h.small,h.rate,h.shift,
      (checks_iff u size h.rate).mp h.checks⟩
  · intro h
    have size := partitionSize u.formulas hol h.coupling h.bound
    exact ⟨(bound_iff u).mpr h.bound,(anchor_iff u).mpr h.point,(small_iff u _).mpr h.small,
      h.coupling,h.shift,(checks_iff u size h.coupling).mpr h.tests⟩

theorem family {l K : ℕ} {C : ℝ} (h₀ : 0 < C) (hol : PartitionHolomorphic)
    (flux : FluxNonneg) : Inputs u l K C ↔ FamilyEstimates u.disk l K C :=
  (grid_iff u hol).trans (family_iff u.formulas h₀ hol flux)

end SectorGap.FromMoments

#print axioms SectorGap.FromMoments.checks_iff
#print axioms SectorGap.FromMoments.grid_iff
#print axioms SectorGap.FromMoments.family
