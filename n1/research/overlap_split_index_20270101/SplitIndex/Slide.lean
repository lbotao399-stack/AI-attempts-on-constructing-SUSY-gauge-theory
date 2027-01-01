import SplitIndex.Positive

/-! Scale the transverse increments down to zero while keeping the longitudinal shift fixed at −1. -/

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
variable [Nonempty I] (W : WilsonFrame I)

def slide (W : WilsonFrame I) (μ : Fin 4) (t : ℝ) :=
  W.chir * (1 + t • across W μ)

theorem slide_star (μ : Fin 4) (t : ℝ) : star (slide W μ t) = slide W μ t := by
  rw [slide,star_mul,star_add,star_one,star_smul,star_trivial,W.chirSA,
    add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,across_star]

theorem slide_square (μ : Fin 4) (t : ℝ) :
    (slide W μ t)^2 = 1 + correctionAt W μ t := by
  rw [pow_two,← slide_star W μ t]
  conv_lhs => rhs; rw [slide_star]
  rw [slide,star_mul,W.chirSA,mul_assoc,← mul_assoc W.chir,W.chirSq,
    one_mul,star_add,star_one,star_smul,star_trivial,correctionAt]
  simp only [add_mul,one_mul,mul_add,mul_one,smul_mul_assoc,mul_smul_comm,
    smul_smul,smul_add]
  abel

theorem slide_gram (μ : Fin 4) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Gram (slide W μ t) 0 := by
  refine ⟨?_, correctionAt W μ t, 0,correction_pos W μ ht.1,correction_bound W μ ht, ?_, ?_⟩
  · exact slide_star W μ t
  · exact (norm_zero).le
  · rw [slide_square,add_zero]

theorem slide_path (μ : Fin 4) : signIndex (slide W μ 1) = signIndex W.chir := by
  let F : Icc (0:ℝ) 1 → Matrix I I ℂ := fun t => slide W μ t.val
  have c : Continuous F := by unfold F slide; fun_prop
  have k (t : Icc (0:ℝ) 1) : Covered (F t) :=
    (slide_gram W μ t.property).cover (by norm_num)
  have e := IndexTransport.path F k c ⟨1,by simp⟩ ⟨0,by simp⟩
  change signIndex (slide W μ 1) = signIndex (slide W μ 0) at e
  simpa only [slide,zero_smul,add_zero,mul_one] using e

end SplitIndex

#print axioms SplitIndex.slide_star
#print axioms SplitIndex.slide_square
#print axioms SplitIndex.slide_gram
#print axioms SplitIndex.slide_path
