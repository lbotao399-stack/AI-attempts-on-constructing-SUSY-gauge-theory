import PathIndex

/-! A charged count is used only at a supported configuration. Integration
is over the full corrected Haar law, with no division by a massless term. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {N : Side}

def CountAt (N : Side) (l : Label) (α : Axis → ℝ) : Prop :=
  chargedCount N l α = 1 ∧ chargedIndex N l α = -1

def SignedCounts (e : Order N) (l : Label) (α : Axis → ℝ) : Prop :=
  chargedCount N l α = 1 ∧ kernelDim (magnetic N l α) 0 = 2 ∧
    chargedIndex N l α = -1 ∧
    (gamma e (magnetic N l α) * (1 - dir e (magnetic N l α))).trace = -2

def IntegralWitness (β : ℝ) (b : Faces N) (l : Label) (e : Order N) (α : Axis → ℝ) : Prop :=
  (∃ z, changeFaces b z = sheets (form l) ∧
    0 < gaugeDensity β b (recentered N l α z) ∧ kernelDim (recentered N l α z) 0 = 2 ∧
    coeffAt e 0 (recentered N l α z) = 0 ∧ 0 < (coeffAt e 1 (recentered N l α z)).re) ∧
  ((partitionPoly β b e).coeff 1).im = 0 ∧ 0 < ((partitionPoly β b e).coeff 1).re ∧
  (partition β b e 0 = 0 ↔ ∀ U ∈ tsupport (gaugeDensity β b), 2 ≤ kernelDim U 0)

theorem from_negative (l : Label) (hn : 20 ≤ N.val) (e : Order N) (α : Axis → ℝ)
    (p : lineChiralDim (N:=N) (angle l α) (0,0) 1 = 0)
    (i : chargedIndex N l α = -1) : CountAt N l α := by
  refine ⟨?_,i⟩
  rw [chargedCount,charged_split _ (magnetic_cap N l α hn) e,p]
  rw [chargedIndex,lineIndex,p] at i
  omega

theorem signed_counts (l : Label) (hn : 20 ≤ N.val) (e : Order N) (α : Axis → ℝ)
    (c : CountAt N l α) : SignedCounts e l α :=
  ⟨c.1,by rw [magnetic_count N l α hn,c.1,mul_one],c.2,
    by rw [magnetic_index _ _ hn e,c.2]; norm_num⟩

theorem integral_of_count (β : ℝ) (b : Faces N) (l : Label) (h : Labelled b l)
    (hn : 20 ≤ N.val) (n : ℕ) (even : N.val = 2*n) (e : Order N)
    (α : Axis → ℝ) (one : chargedCount N l α = 1) : IntegralWitness β b l e α := by
  obtain ⟨z,hz⟩ := to_sheet b l h
  have two : kernelDim (recentered N l α z) 0 = 2 := by
    rw [transported_count N l α hn,one,mul_one]
  refine ⟨⟨z,hz,witness_density_pos β _ _ (recentered_witness b l α z hz hn),two,
    (magnetic_mass_order l α hn n even e z).1 0 (by rw [one]; decide),
    (magnetic_coeff_one l α hn n even e z).mpr one⟩,
    (partition_coeff_nonnegative β b h.1 n even e 1).1,?_,
    constant_zero_iff_floor β b h.1 n even e⟩
  exact (linear_iff_two β b h.1 n even e).mpr
    ⟨_,(recentered_support β b l z hz α).mpr (magnetic_supported β N l α hn),two⟩

theorem path_count (hn : 20 ≤ N.val) (n : ℕ) (even : N.val = 2*n) (e : Order N)
    (α : Axis → ℝ) : CountAt N pathLabel α :=
  from_negative pathLabel hn e α (path_no_plus hn α) (path_index hn n even e α)

theorem path_witness (β : ℝ) (b : Faces N) (h : Labelled b pathLabel)
    (hn : 20 ≤ N.val) (n : ℕ) (even : N.val = 2*n) (e : Order N)
    (α : Axis → ℝ) : SignedCounts e pathLabel α ∧ IntegralWitness β b pathLabel e α :=
  ⟨signed_counts _ hn e α (path_count hn n even e α),
    integral_of_count β b pathLabel h hn n even e α (path_count hn n even e α).1⟩

#print axioms from_negative
#print axioms signed_counts
#print axioms integral_of_count
#print axioms path_count
#print axioms path_witness
end Actual1655.EvenFlux
