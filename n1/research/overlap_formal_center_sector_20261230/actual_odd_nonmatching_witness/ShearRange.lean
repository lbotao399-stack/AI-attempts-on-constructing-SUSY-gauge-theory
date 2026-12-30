import ShearForm

/-! The three-edge estimate at the full magnetic cutoff θ ≤ 0.016.
Use the uniform one-plane comparison on all three active pairs. -/
set_option autoImplicit false
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

theorem shear_square_wide (W : WilsonFrame I) (θ : ℝ) (hp : 0 < θ) (hu : θ ≤ 16/1000)
    (h01 : W.T 0 * W.T 1 = thetaQ θ • (W.T 1 * W.T 0))
    (h02 : W.T 0 * W.T 2 = thetaQ θ • (W.T 2 * W.T 0))
    (h23 : W.T 2 * W.T 3 = thetaQ θ • (W.T 3 * W.T 2))
    (h03 : W.T 0 * W.T 3 = W.T 3 * W.T 0)
    (h12 : W.T 1 * W.T 2 = W.T 2 * W.T 1)
    (h13 : W.T 1 * W.T 3 = W.T 3 * W.T 1) :
    (1-306/100*θ) • (1:Op I) + θ • bothPlanes W ≤ W.H * W.H := by
  let A := (51/50*θ) • (1:Op I)
  have drop : -A ≤ crossInc W 0 2 := by
    apply le_trans _ (theta_correction θ hp hu W 0 2 (by decide) h02)
    rw [sub_eq_add_neg]
    exact le_add_of_nonneg_left (smul_nonneg hp.le (plane_range W 0 2 (by decide)).1)
  have keep := add_le_add (theta_correction θ hp hu W 0 1 (by decide) h01)
    (theta_correction θ hp hu W 2 3 (by decide) h23)
  rw [cross_sum]
  apply le_trans _ (add_le_add (add_le_add (le_refl (1:Op I)) keep)
    (add_le_add (add_le_add drop (cross_good _ _ _ (by decide) h03))
      (add_le_add (cross_good _ _ _ (by decide) h12) (cross_good _ _ _ (by decide) h13))))
  exact le_of_eq (by unfold A bothPlanes spinPenalty; module)

#print axioms shear_square_wide
end Actual1655.EvenFlux
