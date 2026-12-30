import XuGap.WardDeflatedBounded
import XuGap.WardDeflatedBranch

/-!
# Weighting the path before passing through a singular column
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)

theorem vanishing_branch (q : ℕ) (p : Path I (q+1)) (h : amount A (p 0) = 0) :
    ContinuousAt (fun T : Matrix I I ℂ => summand T (q+1) p) A := by
  have hc : chance A (p 0) = 0 := by rw [chance,h,zero_div]
  have he : summand A (q+1) p = 0 := by rw [summand_succ,hc,zero_mul,zero_mul]
  have hb : Continuous (fun T : Matrix I I ℂ => chance T (p 0) * stepCost T ^ (q+1)) :=
    (chance_cont _).mul (stepCost_cont.pow _)
  have ht := hb.tendsto A
  rw [hc,zero_mul] at ht
  unfold ContinuousAt
  dsimp only
  rw [he]
  exact squeeze_zero (fun T => summand_nn T _ _) (fun T => summand_le T _ _) ht

theorem summand_cont (q : ℕ) (p : Path I q) :
    Continuous (fun T : Matrix I I ℂ => summand T q p) := by
  induction q with
  | zero =>
    simp only [summand,probability,estimate,record]
    exact continuous_const
  | succ q ih =>
    apply continuous_iff_continuousAt.mpr
    intro T
    by_cases h : amount T (p 0) = 0
    · exact vanishing_branch T q p h
    simp_rw [summand_succ]
    have hs : Continuous (fun M : Matrix I I ℂ => stepCost M ^ ((8:ℝ)⁻¹)) :=
      stepCost_cont.rpow_const (fun _ => Or.inr (by positivity))
    exact ((chance_cont _).mul hs).continuousAt.mul
      ((ih (Fin.tail p)).continuousAt.comp (advance_cont T _ h))

theorem expected_cont (q : ℕ) : Continuous (fun T : Matrix I I ℂ => expected T q) :=
  continuous_finset_sum _ fun p _ => summand_cont q p

#print axioms XuGap.WardDeflated.vanishing_branch
#print axioms XuGap.WardDeflated.summand_cont
#print axioms XuGap.WardDeflated.expected_cont

end XuGap.WardDeflated
