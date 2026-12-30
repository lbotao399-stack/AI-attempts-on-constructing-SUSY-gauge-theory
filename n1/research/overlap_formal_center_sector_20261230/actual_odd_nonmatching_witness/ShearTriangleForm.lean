import ShearTriangle

/-! Keep the four signed plane corrections on 01, 23, 02, 30.
The 30 plane uses the same shift phase as 01, 02 and 23. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I]

def trianglePlanes (W : WilsonFrame I) : Op I :=
  bothPlanes W + (spinPenalty W 0 2 + spinPenalty W 3 0)

def triangleSelector (W : WilsonFrame I) : Op I :=
  spinSelector W + (planeSelector W 0 2 + planeSelector W 3 0)

theorem triangle_range (W : WilsonFrame I) :
    0 ≤ trianglePlanes W ∧ trianglePlanes W ≤ (8:ℝ) • (1:Op I) := by
  obtain ⟨a,b⟩ := both_range W
  obtain ⟨c,d⟩ := plane_range W 0 2 (by decide)
  obtain ⟨e,f⟩ := plane_range W 3 0 (by decide)
  exact ⟨add_nonneg a (add_nonneg c e),(add_le_add b (add_le_add d f)).trans_eq (by module)⟩

theorem triangle_square [Nonempty I] (W : WilsonFrame I) (θ : ℝ) (hp : 0 < θ)
    (hu : θ ≤ 16/1000)
    (h01 : W.T 0 * W.T 1 = thetaQ θ • (W.T 1 * W.T 0))
    (h02 : W.T 0 * W.T 2 = thetaQ θ • (W.T 2 * W.T 0))
    (h30 : W.T 3 * W.T 0 = thetaQ θ • (W.T 0 * W.T 3))
    (h23 : W.T 2 * W.T 3 = thetaQ θ • (W.T 3 * W.T 2))
    (h12 : W.T 1 * W.T 2 = W.T 2 * W.T 1)
    (h13 : W.T 1 * W.T 3 = W.T 3 * W.T 1) :
    (1-408/100*θ) • (1:Op I) + θ • trianglePlanes W ≤ W.H * W.H := by
  have reverse : crossInc W 0 3 = crossInc W 3 0 := by unfold crossInc; rw [add_comm]
  have a := add_le_add (theta_correction θ hp hu W 0 1 (by decide) h01)
    (theta_correction θ hp hu W 2 3 (by decide) h23)
  have b := add_le_add (theta_correction θ hp hu W 0 2 (by decide) h02)
    (theta_correction θ hp hu W 3 0 (by decide) h30)
  rw [cross_sum,reverse]
  apply le_trans _ (add_le_add (add_le_add (le_refl (1:Op I)) a)
    (add_le_add b (add_le_add (cross_good _ _ _ (by decide) h12)
      (cross_good _ _ _ (by decide) h13))))
  exact le_of_eq (by unfold trianglePlanes bothPlanes spinPenalty; module)

#print axioms triangle_range
#print axioms triangle_square
end Actual1655.EvenFlux
