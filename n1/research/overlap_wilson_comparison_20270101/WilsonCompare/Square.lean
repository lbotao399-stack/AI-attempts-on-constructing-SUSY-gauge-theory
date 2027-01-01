import WilsonCompare.Mix

/-! Exact second difference along the affine segment. Both mixed products are retained. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate ComplexOrder
open XuGap.ActualU1WilsonGapAlgebraU01 XuGap.ActualU1PolarityConvergenceU01
open XuGap.ActualU1MatrixSpectralU01
open XuGap.ActualFiniteSU2OverlapU01 (signCoeff)
open IndexTransport
namespace WilsonCompare

variable {I : Type} [Fintype I] [DecidableEq I]

theorem square (A B : Matrix I I ℂ) (t : ℝ) :
    blend A B t ^ 2 = blend (A^2) (B^2) t - (t*(1-t)) • (A-B)^2 := by
  simp only [blend,pow_two,add_mul,mul_add,sub_mul,mul_sub,
    smul_mul_assoc,mul_smul_comm,smul_smul]
  module

theorem parts {A B P Q E F : Matrix I I ℂ} (t : ℝ)
    (a : A^2=1+P+E) (b : B^2=1+Q+F) :
    blend A B t ^ 2 = 1 + blend P Q t +
      (blend E F t - (t*(1-t)) • (A-B)^2) := by
  rw [square,a,b]
  simp only [blend,smul_add]
  module

theorem correction {A B : Matrix I I ℂ} (h : ‖A-B‖ ≤ 1/2)
    {t : ℝ} (p : t ∈ Icc (0:ℝ) 1) :
    ‖(t*(1-t)) • (A-B)^2‖ ≤ 1/16 := by
  have a := mul_nonneg p.1 (sub_nonneg.mpr p.2)
  rw [norm_smul,Real.norm_of_nonneg a]
  have q : t*(1-t) ≤ 1/4 := by nlinarith [sq_nonneg (t-1/2)]
  have b : ‖(A-B)^2‖ ≤ (1/2:ℝ)^2 :=
    by rw [pow_two,pow_two]; exact (norm_mul_le _ _).trans (mul_self_le_mul_self (norm_nonneg _) h)
  exact (mul_le_mul q b (norm_nonneg _) (by norm_num)).trans (by norm_num)

end WilsonCompare

#print axioms WilsonCompare.square
#print axioms WilsonCompare.parts
#print axioms WilsonCompare.correction
