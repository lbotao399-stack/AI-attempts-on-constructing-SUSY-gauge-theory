import IndexTransport.Transport

/-! Interpolation of two Hermitian matrices and of their positive majorants. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate ComplexOrder
open XuGap.ActualU1WilsonGapAlgebraU01 XuGap.ActualU1PolarityConvergenceU01
open XuGap.ActualU1MatrixSpectralU01
open XuGap.ActualFiniteSU2OverlapU01 (signCoeff)
open IndexTransport
namespace WilsonCompare

variable {I : Type}

def blend (A B : Matrix I I ℂ) (t : ℝ) := (1-t) • A + t • B

theorem continuous_blend (A B : Matrix I I ℂ) : Continuous (blend A B) := by
  unfold blend
  fun_prop

theorem blend_zero (A B : Matrix I I ℂ) : blend A B 0 = A := by simp [blend]

theorem blend_one (A B : Matrix I I ℂ) : blend A B 1 = B := by simp [blend]

variable {A B : Matrix I I ℂ} {t r : ℝ}

theorem hermitian_blend (x : A.IsHermitian) (y : B.IsHermitian) (t : ℝ) :
    (blend A B t).IsHermitian := by
  unfold Matrix.IsHermitian blend
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul,x.eq,y.eq,star_trivial,star_trivial]

variable [Fintype I] [DecidableEq I]

theorem norm_blend (a : ‖A‖ ≤ r) (b : ‖B‖ ≤ r) (h : t ∈ Icc (0:ℝ) 1) :
    ‖blend A B t‖ ≤ r := by
  have e := norm_add_le ((1-t) • A) (t • B)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr h.2),
    Real.norm_of_nonneg h.1] at e
  refine e.trans ?_
  linarith [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr h.2),mul_le_mul_of_nonneg_left b h.1]

theorem scale_pos (x : A.PosSemidef) (h : 0 ≤ t) : (t • A).PosSemidef := by
  have e := x.mul_mul_conjTranspose_same (Real.sqrt t • (1:Matrix I I ℂ))
  rwa [Matrix.conjTranspose_smul,Matrix.conjTranspose_one,star_trivial,
    smul_mul_assoc,one_mul,mul_smul_comm,mul_one,smul_smul,Real.mul_self_sqrt h] at e

theorem positive_blend (x : A.PosSemidef) (y : B.PosSemidef) (h : t ∈ Icc (0:ℝ) 1) :
    (blend A B t).PosSemidef :=
  (scale_pos x (sub_nonneg.mpr h.2)).add (scale_pos y h.1)

end WilsonCompare

#print axioms WilsonCompare.continuous_blend
#print axioms WilsonCompare.blend_zero
#print axioms WilsonCompare.blend_one
#print axioms WilsonCompare.hermitian_blend
#print axioms WilsonCompare.norm_blend
#print axioms WilsonCompare.scale_pos
#print axioms WilsonCompare.positive_blend
