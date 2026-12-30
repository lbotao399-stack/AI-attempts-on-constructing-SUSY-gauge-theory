import ScaleTests
import UniformMove

/-! The real adjoint charge line on the original four signed seams. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

def fluxAngle (N : Side) : ℝ := 2 * strength N

theorem angle_pos (N : Side) : 0 < fluxAngle N := by
  unfold fluxAngle
  exact mul_pos (by norm_num) (strength_pos N)

theorem angle_small {N : Side} (hn : 20 ≤ N.val) : fluxAngle N ≤ 16/1000 := by
  have t : (20:ℝ) ≤ N.val := by exact_mod_cast hn
  have l : (400:ℝ) ≤ (N.val:ℝ)^2 := by nlinarith
  have r := mul_le_mul_of_nonneg_left l (strength_pos N).le
  rw [strength_sq] at r
  unfold fluxAngle
  linarith [form_pi]

theorem pair_at (N : Side) (m : Matching) (α : Axis → ℝ) (i j : Axis)
    (h : fluxM (pairedLabel m) (axesOrder m i) (axesOrder m j) = 1) :
    let T := (oriented N m α).T
    T i * T j = thetaQ (fluxAngle N) • (T j * T i) := by
  have q := magnetic_shift N (pairedLabel m) α (0,0) (axesOrder m i) (axesOrder m j)
  dsimp only at q
  have p : cartanPhase (strength N * (1:ℤ)) (0,0) = thetaQ (fluxAngle N) := by
    simp [cartanPhase,fluxAngle,thetaQ]
  rw [h,p] at q
  exact q

variable {N : Side} (m : Matching) (α : Axis → ℝ)

theorem safe_at (hn : 20 ≤ N.val) : Safe (oriented N m α).H := by
  rw [oriented,perm_hermitian]
  exact (magnetic_safe N (pairedLabel m) α hn).2.2 (0,0)

theorem matching_square (hn : 20 ≤ N.val) :
    let W := oriented N m α
    let θ := fluxAngle N
    (1-51/25*θ) • (1:Op (LineSite N)) + θ • bothPlanes W ≤ W.H * W.H := by
  obtain ⟨_,a,b,c,d,e,f⟩ := paired_table m
  let W := oriented N m α
  have h (i j : Axis) (ne : i ≠ j)
      (p : fluxM (pairedLabel m) (axesOrder m i) (axesOrder m j) = 1) :
      fluxAngle N • spinPenalty W i j - (51/50*fluxAngle N) • (1:Op (LineSite N)) ≤
        crossInc W i j :=
    theta_correction _ (angle_pos N) (angle_small hn) W i j ne (pair_at N m α i j p)
  dsimp only
  rw [cross_sum]
  apply le_add_of_le_of_nonneg _ (add_nonneg
    (add_nonneg (cross_good _ _ _ (by decide) (oriented_cross m α N 0 2 c))
      (cross_good _ _ _ (by decide) (oriented_cross m α N 0 3 d)))
    (add_nonneg (cross_good _ _ _ (by decide) (oriented_cross m α N 1 2 e))
      (cross_good _ _ _ (by decide) (oriented_cross m α N 1 3 f))))
  apply le_trans _ (add_le_add le_rfl (add_le_add (h 0 1 (by decide) a) (h 2 3 (by decide) b)))
  apply le_of_eq
  unfold bothPlanes W
  module

#print axioms angle_pos
#print axioms angle_small
#print axioms pair_at
#print axioms safe_at
#print axioms matching_square
end Actual1655.EvenFlux
