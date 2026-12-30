import PositiveBlock
import ShearRange
import TwistWeyl

/-! No opposite-chirality partners on the path background. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I]

open scoped ComplexOrder in
theorem graded_exclusion (W : WilsonFrame I) (t : ℝ) (ht : 0 < t)
    (g : ∀ w, W.chir *ᵥ w = w → t * (star w ⬝ᵥ w).re ≤ tested (ovEnergy W) w) :
    Module.finrank ℂ (signedSubspace W.overlap W.chir 1) = 0 := by
  have h : signedSubspace W.overlap W.chir 1 = ⊥ := by
    apply eq_bot_iff.mpr
    intro w hw
    obtain ⟨z,p⟩ := (signed_member _ _ _ _).mp hw
    rw [one_smul] at p
    change w = 0
    by_contra ne
    have pos : 0 < (star w ⬝ᵥ w).re := (Complex.pos_iff.mp
      (lt_of_le_of_ne (dotProduct_star_self_nonneg w)
        (Ne.symm (mt dotProduct_star_self_eq_zero.mp ne)))).1
    have b := g w p
    rw [ovEnergy,tested_norm,z] at b
    simp only [star_zero,dotProduct_zero,Complex.zero_re] at b
    exact (mul_pos ht pos).not_ge b
  rw [h,finrank_bot]

variable {N : Side}

theorem path_square (hn : 20 ≤ N.val) (α : Axis → ℝ) :
    let W := firstLine N pathLabel α
    (1-306/100*fluxAngle N) • (1:Op (LineSite N)) + fluxAngle N • bothPlanes W ≤
        W.H * W.H := by
  obtain ⟨a,b,c,d,e,f⟩ := path_weyl N α
  exact shear_square_wide _ _ (angle_pos N) (angle_small hn) a b c d.eq e.eq f.eq

theorem path_positive_gap (hn : 20 ≤ N.val) (α : Axis → ℝ)
    (w : LineSite N → ℂ) (hw : (firstLine N pathLabel α).chir *ᵥ w = w) :
    fluxAngle N/200 * (star w ⬝ᵥ w).re ≤ tested (ovEnergy (firstLine N pathLabel α)) w := by
  let W := firstLine N pathLabel α
  have hp := angle_pos N
  have hu := angle_small hn
  have g := graded_bound (156/100) (306/100) 4 18 _ hp (by linarith) (by norm_num)
    (by linarith) W ((magnetic_safe N pathLabel α hn).2.2 (0,0)) _ _
    (both_range W).1 (both_range W).2 (path_square hn α) (shear_spin W) (spinSelector_chir W)
  have r := tested_mono g w
  obtain ⟨a,_,c,_⟩ := path_weyl N α
  have t := tested_mono (disjoint_floor W _ hp hu a c) w
  have p : tested (spinSelector W) w = (star w ⬝ᵥ w).re := by
    rw [tested,show spinSelector W *ᵥ w = w from shear_positive pathLabel α w hw]
  simp only [tested_sub,tested_add,tested_smul,tested_one,p] at t r
  have z := mul_nonneg hp.le (tested_nonneg w)
  have y : 0 ≤ tested (scalarLap W) w := by linarith
  change _ ≤ tested (ovEnergy W) w
  linarith [mul_le_mul_of_nonneg_right hu y]

theorem path_no_plus (hn : 20 ≤ N.val) (α : Axis → ℝ) :
    lineChiralDim (N:=N) (angle pathLabel α) (0,0) 1 = 0 :=
  graded_exclusion (firstLine N pathLabel α) (fluxAngle N/200)
    (div_pos (angle_pos N) (by norm_num)) (path_positive_gap hn α)

#print axioms graded_exclusion
#print axioms path_square
#print axioms path_positive_gap
#print axioms path_no_plus
end Actual1655.EvenFlux
