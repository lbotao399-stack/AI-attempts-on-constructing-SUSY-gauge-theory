import SplitIndex.Slide

/-! The extra summand has zero sign trace in every nonempty Wilson frame. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate ComplexOrder
open XuGap.ActualU1WilsonGapAlgebraU01 XuGap.ActualU1PolarityConvergenceU01
open XuGap.ActualU1MatrixSpectralU01
open XuGap.ActualFiniteSU2OverlapU01 (signCoeff)
open IndexTransport
open WilsonCompare XuGap.ActualU1BlockShiftU01
namespace SplitIndex

variable {I : Type} [Fintype I] [DecidableEq I]

theorem odd (A : Matrix I I ℂ) : signIndex (-A) = -signIndex A := by
  have q : rest (-A) = rest A := by rw [rest,rest,neg_sq]
  rw [signIndex,signIndex,matrixSign,matrixSign,q,smul_neg,neg_mul,
    Matrix.trace_neg,neg_neg,neg_div,neg_neg]

theorem covered_neg {A : Matrix I I ℂ} (p : Covered A) : Covered (-A) := by
  refine ⟨?_,?_,?_⟩
  · exact p.herm.neg
  · rw [show rest (-A) = rest A by rw [rest,rest,neg_sq]]
    exact p.residual
  · rw [norm_neg]
    exact p.upper

variable [Nonempty I]

theorem anti_zero {A B : Matrix I I ℂ} (p : Covered A) (b : Iso B)
    (e : A * B = -(B * A)) : signIndex A = 0 := by
  have q := b.index p (covered_neg p) (by rw [neg_mul,e,neg_neg])
  rw [odd] at q
  linear_combination -q / 2

theorem chir_zero (W : WilsonFrame I) : signIndex W.chir = 0 := by
  have h := (slide_gram W 0 (t:=0) (by simp)).cover (by norm_num)
  have i : Iso (W.gamma 0) := by
    constructor <;> rw [← Matrix.star_eq_conjTranspose,W.gammaSA,W.gammaSq]
  apply anti_zero _ i (W.graded 0)
  simpa only [slide,zero_smul,add_zero,mul_one] using h

theorem empty_zero (W : WilsonFrame I) (μ : Fin 4) :
    signIndex (slide W μ 1) = 0 :=
  (slide_path W μ).trans (chir_zero W)

end SplitIndex

#print axioms SplitIndex.odd
#print axioms SplitIndex.covered_neg
#print axioms SplitIndex.anti_zero
#print axioms SplitIndex.chir_zero
#print axioms SplitIndex.empty_zero
