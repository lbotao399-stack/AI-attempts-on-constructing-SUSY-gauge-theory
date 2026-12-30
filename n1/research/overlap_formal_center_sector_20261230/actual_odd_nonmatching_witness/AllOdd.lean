import AllBlocks

/-! Unconditional finite Cartan witnesses for every odd external label.
The last equivalence deliberately keeps the support-wide floor visible. -/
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

theorem nonmatching_count (l : Label) (odd : fluxParity l = true)
    (nm : ∀ m, l ≠ pairedLabel m)
    (hn : 20 ≤ N.val) (n : ℕ) (even : N.val = 2*n) (e : Order N) (α : Axis → ℝ) :
    CountAt N l α := by
  by_cases nk : l = fullLabel
  · subst l
    exact full_count hn n even e α
  obtain ⟨_,i,c⟩ := signed_transfer hn n even l odd nm nk α
  rw [CountAt,c,i]
  rcases (shear_forms l odd nm nk).1 with p | p <;> rw [p]
  · exact path_count hn n even e _
  exact triangle_count_wide hn n even e _

theorem odd_counts (l : Label) (odd : fluxParity l = true)
    (hn : 20 ≤ N.val) (n : ℕ) (even : N.val = 2*n) (e : Order N) (α : Axis → ℝ) :
    chargedCount N l α = 1 ∧ kernelDim (magnetic N l α) 0 = 2 ∧
    chargedIndex N l α = -1 ∧
    (gamma e (magnetic N l α) * (1 - dir e (magnetic N l α))).trace = -2 := by
  by_cases family : ∃ m, l = pairedLabel m
  · obtain ⟨m,rfl⟩ := family
    exact matching_counts m hn n even e α
  exact signed_counts l hn e α (nonmatching_count l odd (not_exists.mp family) hn n even e α)

theorem odd_integral (β : ℝ) (b : Faces N) (l : Label) (h : Labelled b l)
    (odd : fluxParity l = true) (hn : 20 ≤ N.val) (n : ℕ) (even : N.val = 2*n)
    (e : Order N) (α : Axis → ℝ) :
    (∃ z, changeFaces b z = sheets (form l) ∧
      0 < gaugeDensity β b (recentered N l α z) ∧
      kernelDim (recentered N l α z) 0 = 2 ∧ coeffAt e 0 (recentered N l α z) = 0 ∧
      0 < (coeffAt e 1 (recentered N l α z)).re) ∧
    ((partitionPoly β b e).coeff 1).im = 0 ∧
    0 < ((partitionPoly β b e).coeff 1).re ∧
    (partition β b e 0 = 0 ↔ ∀ U ∈ tsupport (gaugeDensity β b), 2 ≤ kernelDim U 0) :=
  integral_of_count β b l h hn n even e α (odd_counts l odd hn n even e α).1

#print axioms nonmatching_count
#print axioms odd_counts
#print axioms odd_integral
end Actual1655.EvenFlux
