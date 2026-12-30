import GoT.Defs

/-!
# Expanding the congruence of a spin matrix
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT
namespace SpacetimeMixing

open Complex Matrix

theorem linear_mink (x y z : E4) (a b : ℝ) :
    mink (x + a • y + b • z) = mink x + (a:ℂ) • mink y + (b:ℂ) • mink z := by
  simp only [mink, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,ofReal_add,
    ofReal_mul,add_smul,Finset.sum_add_distrib,Finset.smul_sum,smul_smul]

theorem expand (a b : ℂ) (X P : M2) (e : a^2 = 1+b^2) :
    (a • (1:M2) + b • P) * X * (a • (1:M2) + b • P) =
    X + (a*b) • (P*X + X*P) + (b^2) • (P*X*P + X) := by
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,smul_smul,smul_add]
  rw [← sq a,e,add_smul,one_smul,← sq b,mul_comm b a]
  abel

#print axioms SpacetimeMixing.linear_mink
#print axioms SpacetimeMixing.expand
end SpacetimeMixing
