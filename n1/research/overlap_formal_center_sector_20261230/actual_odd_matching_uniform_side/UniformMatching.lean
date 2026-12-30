import PhysicalSeed

/-! Direct unconditional clients of the assembled graph. No estimate,
index or nullity hypothesis is required for the three matching labels. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {N : Side}

theorem matching_counts (m : Matching) (hn : 20 ≤ N.val)
    (n : ℕ) (even : N.val = 2*n) (e : Order N) (α : Axis → ℝ) :
    chargedCount N (pairedLabel m) α = 1 ∧
    kernelDim (magnetic N (pairedLabel m) α) 0 = 2 ∧
    chargedIndex N (pairedLabel m) α = -1 ∧
    (gamma e (magnetic N (pairedLabel m) α) *
      (1 - dir e (magnetic N (pairedLabel m) α))).trace = -2 := by
  obtain ⟨μ,v,s,seed,neg⟩ := matching_seed m hn n even
  obtain ⟨x,y⟩ := uniform_count m α hn e μ v s seed
  exact ⟨x,y,uniform_sign m α hn e μ v s seed neg⟩

theorem matching_integral (β : ℝ) (b : Faces N) (m : Matching) (h : Labelled b (pairedLabel m))
    (hn : 20 ≤ N.val) (n : ℕ) (even : N.val = 2*n) (e : Order N)
    (α : Axis → ℝ) :
    (∃ z, changeFaces b z = sheets (form (pairedLabel m)) ∧
      0 < gaugeDensity β b (recentered N (pairedLabel m) α z) ∧
      kernelDim (recentered N (pairedLabel m) α z) 0 = 2 ∧
      coeffAt e 0 (recentered N (pairedLabel m) α z) = 0 ∧
      0 < (coeffAt e 1 (recentered N (pairedLabel m) α z)).re) ∧
    ((partitionPoly β b e).coeff 1).im = 0 ∧
    0 < ((partitionPoly β b e).coeff 1).re ∧
    (partition β b e 0 = 0 ↔ ∀ U ∈ tsupport (gaugeDensity β b), 2 ≤ kernelDim U 0) := by
  obtain ⟨μ,v,s,seed,_⟩ := matching_seed m hn n even
  exact uniform_vacuum β b m h hn n even e μ v s seed α

#print axioms matching_counts
#print axioms matching_integral
end Actual1655.EvenFlux
