import TestComplete
import WilsonLimit
import MagneticCycle
import MagneticShift
import FundamentalObstruction

/-! Joint import and the integrated application with only a sector-wide
floor and one strict test. The floor obviates a separate index test. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux


theorem certified_gateway {N : Side}
    (β : ℝ) (b : Faces N) (l : Label) (h : Labelled b l)
    (α : Axis → ℝ) (hn : 20 ≤ N.val) (n : ℕ) (even : N.val = 2*n) (e : Order N)
    (floor : ∀ U ∈ tsupport (gaugeDensity β b), 2*1 ≤ kernelDim U 0)
    (j : ℕ)
    (i : LineSite N) (Q : Op (LineSite N)) (test : PinTest (firstLine N l α) i Q j) :
    kernelDim (magnetic N l α) 0 = 2 ∧ partition β b e 0 = 0 ∧
    ((partitionPoly β b e).coeff 1).im = 0 ∧ 0 < ((partitionPoly β b e).coeff 1).re := by
  have d := trunc_nonsingular _ ((magnetic_safe N l α hn).2.2 _) i Q j test
  have upper : chargedCount N l α ≤ 1 := single_test _ i i d
  refine ⟨?_,above_floor β b l h α hn n even e floor upper⟩
  obtain ⟨z,hz⟩ := to_sheet b l h
  have lower := floor _ ((recentered_support β b l z hz α).mpr (magnetic_supported β N l α hn))
  rw [transported_count _ _ _ hn] at lower
  rw [magnetic_count _ _ _ hn]
  omega

#print axioms certified_gateway
end Actual1655.EvenFlux
