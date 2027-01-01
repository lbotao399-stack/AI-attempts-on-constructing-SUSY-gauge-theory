import PositiveBlock

/-! Conjugate the square-root minorant before controlling the spin
weights. This keeps the off-diagonal Wilson terms paired. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

theorem averaged_bound (a b m θ : ℝ) (hp : 0 < θ)
    (ha : θ*a^2+b ≤ 2*a) (hm : 49/100*m ≤ 2*a) (hz : 0 ≤ 1-a*θ)
    (W : WilsonFrame I) (h : Safe W.H) (B P : Op I)
    (lo : 0 ≤ B) (hi : B ≤ m • (1:Op I))
    (energy : (1-b*θ) • (1:Op I) + θ • B ≤ W.H * W.H)
    (spin : (4:ℝ) • P - (12:ℝ) • scalarLap W ≤ B + W.chir * B * W.chir) :
    (2-588/100*θ) • scalarLap W + (196/100*θ) • P - (2*a*θ) • (1:Op I)
      ≤ (64:ℝ) • ovEnergy W := by
  let R := (1-a*θ) • (1:Op I) + (49/100*θ) • B
  have r : R ≤ absWilson W := by
    apply square_compare R (absWilson W)
      (add_nonneg (smul_nonneg hz zero_le_one) (smul_nonneg (by linarith) lo))
      (absWilson_pos W h)
    rw [absWilson_sq W h]
    exact (support_square a b m θ hp ha hm B lo hi).trans energy
  have s := star_right_conjugate_le_conjugate r W.chir
  unfold R at r s
  rw [W.chirSA.star_eq,mul_add,add_mul,Algebra.mul_smul_comm,mul_one,
    Algebra.smul_mul_assoc,W.chirSq,Algebra.mul_smul_comm,Algebra.smul_mul_assoc] at s
  apply le_trans _ (weighted_sandwich W h).2
  apply le_trans _ (add_le_add (add_le_add r s) (le_refl (W.H0 + star W.H0)))
  apply sub_nonneg.mp
  refine (smul_nonneg (by linarith : 0 ≤ 49/100*θ) (sub_nonneg.mpr spin)).trans_eq ?_
  unfold scalarLap
  module

theorem averaged_positive (a b m k t θ : ℝ) (hp : 0 < θ) (hu : θ ≤ 16/1000)
    (sep : 64/400 ≤ (2-588/100*(16/1000))*k + 196/100*t - 2*a)
    (ha : θ*a^2+b ≤ 2*a) (hm : 49/100*m ≤ 2*a) (hz : 0 ≤ 1-a*θ)
    (W : WilsonFrame I) (h : Safe W.H) (B P : Op I)
    (lo : 0 ≤ B) (hi : B ≤ m • (1:Op I))
    (energy : (1-b*θ) • (1:Op I) + θ • B ≤ W.H * W.H)
    (spin : (4:ℝ) • P - (12:ℝ) • scalarLap W ≤ B + W.chir * B * W.chir)
    (lap : (k*θ) • (1:Op I) ≤ scalarLap W)
    (w : I → ℂ) (law : t * (star w ⬝ᵥ w).re ≤ tested P w) :
    θ/400 * (star w ⬝ᵥ w).re ≤ tested (ovEnergy W) w := by
  have r := tested_mono (averaged_bound a b m θ hp ha hm hz W h B P lo hi energy spin) w
  have l := tested_mono lap w
  simp only [tested_sub,tested_add,tested_smul,tested_one] at r l
  have n := mul_nonneg hp.le (tested_nonneg w)
  have q : 0 ≤ scalarLap W := by
    rw [scalarLap,← scalarLap_formula]
    exact Finset.sum_nonneg (fun i _ => W.lap_nonneg i)
  have z : 0 ≤ tested (scalarLap W) w := by simpa [tested] using tested_mono q w
  linarith [mul_le_mul_of_nonneg_right hu z, mul_le_mul_of_nonneg_left law hp.le,
    mul_le_mul_of_nonneg_right sep n]

#print axioms averaged_bound
#print axioms averaged_positive
end Actual1655.EvenFlux
