import KSite
import ShearForm

/-! All six positively oriented magnetic planes of the complete graph. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 800000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I]

def fullPlanes (W : WilsonFrame I) : Op I :=
  bothPlanes W + ((spinPenalty W 0 2 + spinPenalty W 0 3) +
    (spinPenalty W 1 2 + spinPenalty W 1 3))

def fullSelector (W : WilsonFrame I) : Op I :=
  spinSelector W + ((planeSelector W 0 2 + planeSelector W 0 3) +
    (planeSelector W 1 2 + planeSelector W 1 3))

theorem full_range (W : WilsonFrame I) :
    0 ≤ fullPlanes W ∧ fullPlanes W ≤ (12:ℝ) • (1:Op I) := by
  obtain ⟨a,b⟩ := both_range W
  obtain ⟨c,d⟩ := plane_range W 0 2 (by decide)
  obtain ⟨e,f⟩ := plane_range W 0 3 (by decide)
  obtain ⟨g,h⟩ := plane_range W 1 2 (by decide)
  obtain ⟨i,j⟩ := plane_range W 1 3 (by decide)
  exact ⟨add_nonneg a (add_nonneg (add_nonneg c e) (add_nonneg g i)),
    (add_le_add b (add_le_add (add_le_add d f) (add_le_add h j))).trans_eq (by module)⟩

theorem full_fixed (W : WilsonFrame I) :
    W.chir * fullSelector W * W.chir = fullSelector W := by
  simp only [fullSelector,mul_add,add_mul,spinSelector_chir,planeSelector_chir]

theorem full_bound [Nonempty I] (W : WilsonFrame I) (θ : ℝ) (hp : 0 < θ)
    (hu : θ ≤ 16/1000)
    (h01 : W.T 0 * W.T 1 = thetaQ θ • (W.T 1 * W.T 0))
    (h02 : W.T 0 * W.T 2 = thetaQ θ • (W.T 2 * W.T 0))
    (h03 : W.T 0 * W.T 3 = thetaQ θ • (W.T 3 * W.T 0))
    (h12 : W.T 1 * W.T 2 = thetaQ θ • (W.T 2 * W.T 1))
    (h13 : W.T 1 * W.T 3 = thetaQ θ • (W.T 3 * W.T 1))
    (h23 : W.T 2 * W.T 3 = thetaQ θ • (W.T 3 * W.T 2)) :
    (1-612/100*θ) • (1:Op I) + θ • fullPlanes W ≤ W.H * W.H := by
  rw [cross_sum]
  have a := add_le_add (theta_correction θ hp hu W 0 1 (by decide) h01)
    (theta_correction θ hp hu W 2 3 (by decide) h23)
  have b := add_le_add (theta_correction θ hp hu W 0 2 (by decide) h02)
    (theta_correction θ hp hu W 0 3 (by decide) h03)
  have c := add_le_add (theta_correction θ hp hu W 1 2 (by decide) h12)
    (theta_correction θ hp hu W 1 3 (by decide) h13)
  apply le_trans _ (add_le_add (add_le_add (le_refl (1:Op I)) a) (add_le_add b c))
  exact le_of_eq (by unfold fullPlanes bothPlanes spinPenalty; module)

theorem full_weyl (N : Side) (α : Axis → ℝ) :
    let A := (firstLine N fullLabel α).T
    let q := thetaQ (fluxAngle N)
    A 0 * A 1 = q • (A 1 * A 0) ∧ A 0 * A 2 = q • (A 2 * A 0) ∧
    A 0 * A 3 = q • (A 3 * A 0) ∧ A 1 * A 2 = q • (A 2 * A 1) ∧
    A 1 * A 3 = q • (A 3 * A 1) ∧ A 2 * A 3 = q • (A 3 * A 2) := by
  obtain ⟨_,_,a,b,c,d,e,f⟩ := k_full_table
  have w := magnetic_shift N fullLabel α (0,0)
  have q : cartanPhase (strength N * (1:ℤ)) (0,0) = thetaQ (fluxAngle N) := by
    simp [cartanPhase,thetaQ,fluxAngle]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa only [a,q] using! w 0 1
  · simpa only [b,q] using! w 0 2
  · simpa only [c,q] using! w 0 3
  · simpa only [d,q] using! w 1 2
  · simpa only [e,q] using! w 1 3
  · simpa only [f,q] using! w 2 3

theorem full_square {N : Side} (hn : 20 ≤ N.val) (α : Axis → ℝ) :
    let W := firstLine N fullLabel α
    (1-612/100*fluxAngle N) • (1:Op (LineSite N)) + fluxAngle N • fullPlanes W ≤
      W.H * W.H := by
  obtain ⟨a,b,c,d,e,f⟩ := full_weyl N α
  exact full_bound _ _ (angle_pos N) (angle_small hn) a b c d e f

#print axioms full_range
#print axioms full_fixed
#print axioms full_bound
#print axioms full_weyl
#print axioms full_square
end Actual1655.EvenFlux
