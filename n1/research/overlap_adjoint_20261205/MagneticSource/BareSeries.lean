import BareSector

/-!
# The donor polarity series preserves the quaternionic structure
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open XuGap.ActualFiniteSU2OverlapU01 (spinJ liftSpin gammaSpin gradingSpin chir adjColor
  advance polarity slack signCoeff wilsonX wilsonH wilsonLap wilsonDiff shift spinSeam)
open XuGap.ActualNativeQuaternionicMatrix
open Matrix
open scoped ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I]
variable {J A B : Matrix I I ℂ}

theorem real_pow (h : jReal J A) (k : ℕ) : jReal J (A^k) := by
  induction k with
  | zero => rw [pow_zero]; exact jReal_one _
  | succ k ih => rw [pow_succ]; exact jReal_mul _ _ _ ih h

omit [DecidableEq I] in
theorem real_zero (J : Matrix I I ℂ) : jReal J 0 := by
  simp [jReal]

omit [DecidableEq I] in
theorem real_sum {α : Type*} (s : Finset α) (f : α → Matrix I I ℂ)
    (h : ∀ i, jReal J (f i)) : jReal J (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact real_zero _
  | @insert i s hi ih => rw [sum_insert hi]; exact jReal_add _ _ _ (h i) ih

omit [DecidableEq I] in
theorem real_series (f : ℕ → Matrix I I ℂ) (h : ∀ i, jReal J (f i)) :
    jReal J (∑' i, f i) := by
  by_cases hs : Summable f
  · have l : Continuous (fun M : Matrix I I ℂ => M * J) := by fun_prop
    have r : Continuous (fun M : Matrix I I ℂ => J * M.map star) := by
      have p : Continuous (fun M : Matrix I I ℂ => M.map star) :=
        continuous_pi fun i => continuous_pi fun j =>
          continuous_star.comp ((continuous_apply j).comp (continuous_apply i))
      exact continuous_const.mul p
    exact (isClosed_eq l r).mem_of_tendsto hs.hasSum (Filter.Eventually.of_forall fun s =>
      real_sum s f h)
  rw [tsum_eq_zero_of_not_summable hs]
  exact real_zero _

omit [DecidableEq I] in
theorem real_scaled (h : jReal J A) (z : ℂ) (r : star z = z) :
    jReal J (z • A) := by
  have e : (z.re:ℂ) = z := by
    apply Complex.ext
    · rfl
    · have q := congrArg Complex.im r
      simp [Complex.star_def] at q
      simp
      linarith
  rw [←e]
  exact jReal_real_smul _ _ _ h

theorem real_polar {M K : Op n} (h : jReal K M) : jReal K (polarity M) := by
  have w : jReal K (slack M) :=
    jReal_sub _ _ _ (jReal_one _) (real_scaled (real_pow h 2) _ (by norm_num))
  exact jReal_mul _ _ _ (real_scaled h _ (by norm_num))
    (real_series _ fun i => jReal_real_smul _ _ (signCoeff i) (real_pow w i))

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.real_pow
#print axioms XuGap.MagneticGrid.real_zero
#print axioms XuGap.MagneticGrid.real_sum
#print axioms XuGap.MagneticGrid.real_series
#print axioms XuGap.MagneticGrid.real_scaled
#print axioms XuGap.MagneticGrid.real_polar
