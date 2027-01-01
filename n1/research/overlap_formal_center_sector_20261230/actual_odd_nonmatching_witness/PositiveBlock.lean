import MagneticUncertainty

/-! Restrict to positive chirality. Together with a negative index this
excludes all additional opposite-grade pairs, without a trial spinor. -/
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

theorem support_chord (a b m θ x : ℝ) (hp : 0 < θ)
    (ha : θ*a^2+b ≤ 2*a) (hm : 49/100*m ≤ 2*a) (hx : 0 ≤ x) (hu : x ≤ m) :
    (1-a*θ+49/100*θ*x)^2 ≤ 1-b*θ+θ*x := by
  have h : (49/100*x-a)^2 ≤ a^2 := by
    nlinarith [mul_le_mul_of_nonneg_right (show 49/100*x ≤ 2*a by linarith) hx]
  have d := (mul_le_mul_of_nonneg_left h hp.le).trans (show θ*a^2 ≤ 2*a-b by linarith)
  linarith [mul_le_mul_of_nonneg_left d hp.le, mul_nonneg hp.le hx]

theorem support_square (a b m θ : ℝ) (hp : 0 < θ)
    (ha : θ*a^2+b ≤ 2*a) (hm : 49/100*m ≤ 2*a)
    (B : Op I) (lo : 0 ≤ B) (hi : B ≤ m • (1:Op I)) :
    let R := (1-a*θ) • (1:Op I) + (49/100*θ) • B
    R*R ≤ (1-b*θ) • (1:Op I) + θ • B := by
  obtain ⟨V,d,h⟩ := spectral_exists B (.of_nonneg lo)
  rw [h,← spectral_zero V,spectral_le] at lo
  rw [h,← spectral_one V,spectral_smul,spectral_le] at hi
  dsimp only
  rw [h,← spectral_one V,spectral_smul,spectral_smul,spectral_add,spectral_mul,
    spectral_smul,spectral_smul,spectral_add,spectral_le]
  intro i
  have u := hi i
  simp only [Pi.add_apply,Pi.mul_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one] at u ⊢
  simpa only [sq] using support_chord a b m θ (d i) hp ha hm (lo i) u

variable [Nonempty I]

theorem graded_bound (a b m c θ : ℝ) (hp : 0 < θ)
    (ha : θ*a^2+b ≤ 2*a) (hm : 49/100*m ≤ 2*a) (hz : 0 ≤ 1-a*θ)
    (W : WilsonFrame I) (h : Safe W.H) (B P : Op I)
    (lo : 0 ≤ B) (hi : B ≤ m • (1:Op I))
    (energy : (1-b*θ) • (1:Op I) + θ • B ≤ W.H * W.H)
    (spin : (9/5:ℝ) • P - c • scalarLap W ≤ B) (fixed : W.chir * P * W.chir = P) :
    (2-98/100*c*θ) • scalarLap W + (1764/1000*θ) • P - (2*a*θ) • (1:Op I)
      ≤ (64:ℝ) • ovEnergy W := by
  let R := (1-a*θ) • (1:Op I) + (49/100*θ) • B
  have r : (1-a*θ) • (1:Op I) + (49/100*θ) • ((9/5:ℝ) • P - c • scalarLap W)
        ≤ absWilson W := by
    apply le_trans (b:=R)
    · exact add_le_add le_rfl (smul_le_smul_of_nonneg_left spin (by linarith))
    apply square_compare R (absWilson W)
      (add_nonneg (smul_nonneg hz zero_le_one) (smul_nonneg (by linarith) lo))
      (absWilson_pos W h)
    rw [absWilson_sq W h]
    exact (support_square a b m θ hp ha hm B lo hi).trans energy
  have s := star_right_conjugate_le_conjugate r W.chir
  rw [W.chirSA.star_eq,mul_add,add_mul,Algebra.mul_smul_comm,mul_one,
    Algebra.smul_mul_assoc,W.chirSq,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,
    mul_sub,sub_mul,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,fixed,
    Algebra.mul_smul_comm,Algebra.smul_mul_assoc,lap_fixed] at s
  apply le_trans _ (weighted_sandwich W h).2
  apply le_trans _ (add_le_add (add_le_add r s) (le_refl (W.H0 + star W.H0)))
  apply le_of_eq
  unfold scalarLap
  module

#print axioms support_chord
#print axioms support_square
#print axioms graded_bound
end Actual1655.EvenFlux
