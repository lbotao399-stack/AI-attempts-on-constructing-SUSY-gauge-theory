import OddMinimal
import UniformConstants

/-! From the magnetic square to a scale-sensitive overlap lower bound. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I]

def rootAt (θ : ℝ) (B : Op I) :=
  (1-103/100*θ) • (1:Op I) + (49/100*θ) • B

theorem chord_at (θ : ℝ) (hp : 0 < θ) (hu : θ ≤ 16/1000) (x : ℝ)
    (l : 0 ≤ x) (r : x ≤ 4) :
    (1-103/100*θ + 49/100*θ*x)^2 ≤ 1-51/25*θ + θ*x := by
  have p : (49/100*x - 103/100)^2 ≤ (103/100:ℝ)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right r l]
  have a : θ * (49/100*x - 103/100)^2 ≤ 1/50 :=
    (mul_le_mul hu p (sq_nonneg _) (by norm_num)).trans (by norm_num)
  linarith [mul_le_mul_of_nonneg_left a hp.le,mul_nonneg hp.le l]

theorem root_chord (θ : ℝ) (hp : 0 < θ) (hu : θ ≤ 16/1000)
    (B : Op I) (lo : 0 ≤ B) (hi : B ≤ (4:ℝ) • (1:Op I)) :
    rootAt θ B * rootAt θ B ≤ (1-51/25*θ) • (1:Op I) + θ • B := by
  obtain ⟨V,d,h⟩ := spectral_exists B (.of_nonneg lo)
  rw [h,← spectral_zero V,spectral_le] at lo
  rw [h,← spectral_one V,spectral_smul,spectral_le] at hi
  rw [rootAt,h,← spectral_one V,spectral_smul,spectral_smul,spectral_add,spectral_mul,
    spectral_smul,spectral_smul,spectral_add,spectral_le]
  intro i
  have u := hi i
  simp only [Pi.add_apply,Pi.mul_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one] at u ⊢
  simpa only [sq] using chord_at θ hp hu (d i) (lo i) u

variable [Nonempty I]

theorem spin_lower_at (θ : ℝ) (hp : 0 < θ) (hu : θ ≤ 16/1000)
    (W : WilsonFrame I) (h : Safe W.H) (B P : Op I)
    (lo : 0 ≤ B) (hi : B ≤ (4:ℝ) • (1:Op I))
    (energy : (1-51/25*θ) • (1:Op I) + θ • B ≤ W.H * W.H)
    (spin : P - (2:ℝ) • scalarLap W ≤ B) :
    (1-103/100*θ) • (1:Op I) + (49/100*θ) • (P - (2:ℝ) • scalarLap W) ≤
      absWilson W := by
  apply le_trans (b:=rootAt θ B)
  · exact add_le_add le_rfl (smul_le_smul_of_nonneg_left spin (by linarith))
  apply square_compare (rootAt θ B) (absWilson W)
    (add_nonneg (smul_nonneg (by linarith) zero_le_one) (smul_nonneg (by linarith) lo))
    (absWilson_pos W h)
  rw [absWilson_sq W h]
  exact (root_chord θ hp hu B lo hi).trans energy

theorem weighted_lower_at (θ : ℝ) (hp : 0 < θ) (hu : θ ≤ 16/1000)
    (W : WilsonFrame I) (h : Safe W.H) (B P : Op I)
    (lo : 0 ≤ B) (hi : B ≤ (4:ℝ) • (1:Op I))
    (energy : (1-51/25*θ) • (1:Op I) + θ • B ≤ W.H * W.H)
    (spin : P - (2:ℝ) • scalarLap W ≤ B) (fixed : W.chir * P * W.chir = P) :
    (2-196/100*θ) • scalarLap W + (98/100*θ) • P - (206/100*θ) • (1:Op I)
      ≤ (64:ℝ) • ovEnergy W := by
  have r := spin_lower_at θ hp hu W h B P lo hi energy spin
  have s := star_right_conjugate_le_conjugate r W.chir
  rw [W.chirSA.star_eq,mul_add,add_mul,Algebra.mul_smul_comm,mul_one,
    Algebra.smul_mul_assoc,W.chirSq,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,
    mul_sub,sub_mul,fixed,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,lap_fixed] at s
  apply le_trans _ (weighted_sandwich W h).2
  apply le_trans _ (add_le_add (add_le_add r s) (le_refl (W.H0 + star W.H0)))
  apply le_of_eq
  unfold scalarLap
  module


#print axioms chord_at
#print axioms root_chord
#print axioms spin_lower_at
#print axioms weighted_lower_at
end Actual1655.EvenFlux
