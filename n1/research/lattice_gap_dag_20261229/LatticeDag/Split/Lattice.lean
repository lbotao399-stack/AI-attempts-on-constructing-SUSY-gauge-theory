import LatticeDag.Split.Partition

/-!
# The lattices of the notes

The notes use one explicit set of lattices: spacings `1 / (32 · 3^j · 3^(l N))` and periods `3^i`. With this choice `Grid` and the clauses `side`, `size` of
`TwoBoxes` are theorems. `j` and `l` stay free, because the notes take them large. The bare coupling is not made explicit: in the notes it solves a condition in each box.
[OA overlap_occupied_trajectory_dec24.md §1: "For physical side `3^i` ... `a_s = 1/(n_0 L^s)`"; OA overlap_schedule_common_dec26.md (1), (4)]
-/

noncomputable section

open scoped Topology
open Filter Set LatticeGap LatticeDag.BoundsSplit

namespace LatticeDag

/-- The lattices of a trajectory after some periods and cutoffs were dropped: `s N` and `p i` are the numbers of those that are kept. -/
structure ExplicitLattice (tr : Trajectory) (j l : ℕ) : Prop where
  pos : 0 < l
  spacing : ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ N, tr.a N = 1 / (32 * 3 ^ j * 3 ^ (l * s N))
  side : ∃ p : ℕ → ℕ, StrictMono p ∧ ∀ i, tr.side i = 3 ^ p i

/-- Dropping more periods and cutoffs keeps the form. -/
theorem ExplicitLattice.sub {tr : Trajectory} {j l : ℕ} (h : ExplicitLattice tr j l) {p c : ℕ → ℕ} (hp : StrictMono p) (hc : StrictMono c) :
    ExplicitLattice (tr.sub p c hp hc) j l := by
  obtain ⟨s, hs, es⟩ := h.spacing
  obtain ⟨q, hq, eq⟩ := h.side
  exact ⟨h.pos, ⟨s ∘ c, hs.comp hc, fun N => es (c N)⟩, ⟨q ∘ p, hq.comp hp, fun i => eq (p i)⟩⟩

/-- The form of the lattices does not depend on the gluino mass. -/
theorem ExplicitLattice.of_massless {tr tr' : Trajectory} {j l : ℕ} (e : massless tr = massless tr') (h : ExplicitLattice tr' j l) : ExplicitLattice tr j l :=
  have h' : ExplicitLattice (massless tr') j l := ⟨h.pos, h.spacing, h.side⟩
  have k : ExplicitLattice (massless tr) j l := e ▸ h'
  ⟨k.pos, k.spacing, k.side⟩

/-- **`Grid`**, if the first spacing `a₀` of the notes is one of the numbers `1 / (32 · 3^r)`. -/
theorem ExplicitLattice.grid {tr : Trajectory} {j l : ℕ} (h : ExplicitLattice tr j l) {D : Notes tr} (h0 : ∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) : Grid D := by
  obtain ⟨s, hs, es⟩ := h.spacing
  obtain ⟨p, hp, ep⟩ := h.side
  obtain ⟨r, hr⟩ := h0
  refine ⟨by rw [hr]; positivity, ?_, fun x => ?_⟩
  · filter_upwards [hs.tendsto_atTop.eventually_ge_atTop r] with N hN
    have le : r ≤ j + l * s N := hN.trans ((Nat.le_mul_of_pos_left _ h.pos).trans (Nat.le_add_left _ _))
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le le
    refine ⟨3 ^ u, ?_⟩
    have e : (3 : ℝ) ^ j * 3 ^ (l * s N) = 3 ^ r * 3 ^ u := by rw [← pow_add, ← pow_add, hu]
    rw [hr, es, mul_assoc, e]; push_cast; field_simp; ring
  · obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (4 * 3 ^ r * x) (show (1 : ℝ) < 3 by norm_num)
    refine ⟨8 * 3 ^ t, ?_, ?_⟩
    · rw [hr]; push_cast
      rw [show (8 * 3 ^ t : ℝ) * (1 / (32 * 3 ^ r)) = 3 ^ t / (4 * 3 ^ r) by field_simp; ring, lt_div_iff₀ (by positivity)]
      linarith
    · filter_upwards [hp.tendsto_atTop.eventually_ge_atTop t] with i hi
      obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hi
      refine ⟨3 ^ (u + r), ?_⟩
      rw [ep, hr, hu]; push_cast; field_simp; ring

namespace Energy

/-- The lattices of the notes for a family of couplings, before any period or cutoff is dropped. -/
structure Lattices (fam : CouplingFamily) (j l : ℕ) : Prop where
  pos : 0 < l
  spacing : ∀ N, (fam.tr fam.lo).a N = 1 / (32 * 3 ^ j * 3 ^ (l * N))
  side : ∀ i, (fam.tr fam.lo).side i = 3 ^ i

theorem Lattices.explicit {fam : CouplingFamily} {j l : ℕ} (h : Lattices fam j l) (δ : ℝ) : ExplicitLattice (fam.tr δ) j l :=
  ⟨h.pos, ⟨id, strictMono_id, fun N => by rw [fam.a_common δ fam.lo]; exact h.spacing N⟩, ⟨id, strictMono_id, fun i => by rw [fam.side_common δ fam.lo]; exact h.side i⟩⟩

/-- The clause `coupling` of `TwoBoxes`, for boxes that differ by `l K` steps in the period and `K` steps in the cutoff: **the part that needs physics**.
[Vacuum energy (15), (16); Division periods §§1, 2; Occupied trajectory (6)] -/
def CouplingShift (fam : CouplingFamily) (l K : ℕ) (C₁ : ℝ) : Prop :=
  ∀ i N, ∀ δ ∈ Icc (fam.lo + C₁) fam.hi, ∃ δ' ∈ Icc (δ - C₁) δ, (fam.tr δ).β (i + l * K) N = (fam.tr δ').β i (N + K)

/-- **`TwoBoxes`** on the lattices of the notes. -/
theorem Lattices.twoBoxes {fam : CouplingFamily} {j l K : ℕ} {C₁ : ℝ} (h : Lattices fam j l) (hK : 0 < K) (shift : CouplingShift fam l K C₁) :
    TwoBoxes fam (l * K) K C₁ where
  side := ⟨3 ^ (l * K), one_lt_pow₀ (by norm_num) (Nat.mul_pos h.pos hK).ne', fun i => by rw [h.side, h.side, pow_add, mul_comm]⟩
  size i N := by
    have e1 := (fam.tr fam.lo).lattice_side (i + l * K) N
    have e2 := (fam.tr fam.lo).lattice_side i (N + K)
    rw [h.side, h.spacing] at e1 e2
    have e3 : ((((fam.tr fam.lo).lattice (i + l * K) N).n : ℕ) : ℝ) = (((fam.tr fam.lo).lattice i (N + K)).n : ℕ) := by
      rw [mul_one_div, div_eq_iff (by positivity)] at e1 e2
      rw [e1, e2, mul_add, pow_add, pow_add]; ring
    exact_mod_cast e3
  coupling := shift

/-- The core leaves about the family on the lattices of the notes: as `CoreLeaves`, with `CouplingShift` in place of `TwoBoxes` and
`PartitionBound` in place of `PartitionSize`. -/
structure FamilyEstimates {fam : CouplingFamily} (S : Disk fam) (l K : ℕ) (C₁ : ℝ) : Prop where
  bound : PartitionBound S
  point : OnePoint S
  twist : TwistBound S
  small : SmallBoxes S (l * K)
  coupling : CouplingRate S
  shift : CouplingShift fam l K C₁
  growth : EnergyGrowth S
  sign : EnergyNonneg S

theorem FamilyEstimates.core {fam : CouplingFamily} {S : Disk fam} {j l K : ℕ} {C₁ : ℝ} (e : FamilyEstimates S l K C₁) (h : Lattices fam j l) (hK : 0 < K)
    {W : ℕ → ℕ → ℂ → ℂ} (form : Formulas S W) (hol : PartitionHolomorphic) :
    CoreLeaves S (l * K) K C₁ :=
  ⟨partitionSize form hol e.coupling e.bound, e.point, e.twist, e.small, e.coupling, h.twoBoxes hK e.shift, e.growth, e.sign⟩

end Energy

end LatticeDag

#print axioms LatticeDag.ExplicitLattice.grid
#print axioms LatticeDag.Energy.Lattices.twoBoxes
