import XuGap.WardDeflatedEstimator

/-!
# Zero-probability directions and continuity of a nonzero transition
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)

omit [DecidableEq I] in
theorem energy_cont {J : Type*} [Fintype J] : Continuous (energy (I := I) (J := J)) := by
  simp_rw [show (energy (I := I) (J := J)) =
    fun T : Matrix I J ℂ => ∑ i, ∑ j, ‖T i j‖ ^ 2 from funext energy_eq]
  apply continuous_finset_sum
  intro i _
  apply continuous_finset_sum
  intro j _
  exact ((continuous_apply j).comp (continuous_apply i)).norm.pow _

theorem column_cont (i : I) : Continuous (fun T : Matrix I I ℂ => column T i) := by
  apply continuous_matrix
  intro j k
  simp [column,axis,Matrix.mul_apply]
  exact (continuous_apply i).comp (continuous_apply j)

theorem amount_cont (j : Option I) : Continuous (fun T : Matrix I I ℂ => amount T j) := by
  cases j with
  | none => exact continuous_const
  | some i => exact energy_cont.comp (column_cont i)

omit [DecidableEq I] in
theorem stepCost_cont : Continuous (stepCost (I := I)) :=
  continuous_const.add energy_cont

theorem chance_cont (j : Option I) : Continuous (fun T : Matrix I I ℂ => chance T j) :=
  (amount_cont j).div stepCost_cont (fun T => (stepCost_pos T).ne')

theorem advance_cont (j : Option I) (h : amount A j ≠ 0) :
    ContinuousAt (fun T : Matrix I I ℂ => advance T j) A := by
  cases j with
  | none => exact continuousAt_id
  | some i =>
    have he : Continuous fun T : Matrix I I ℂ => (energy (column T i):ℂ) :=
      Complex.continuous_ofReal.comp (energy_cont.comp (column_cont i))
    have hc : Continuous fun T : Matrix I I ℂ => column T i * (column T i)ᴴ := by
      apply continuous_matrix
      intro j k
      simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_unique]
      exact ((continuous_apply _).comp ((continuous_apply _).comp (column_cont i))).mul
        ((continuous_apply _).comp ((continuous_apply _).comp (column_cont i))).star
    have hn : (energy (column A i):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
    exact (continuousAt_const.sub ((he.continuousAt.inv₀ hn).smul hc.continuousAt)).mul
      continuousAt_id

#print axioms XuGap.WardDeflated.energy_cont
#print axioms XuGap.WardDeflated.column_cont
#print axioms XuGap.WardDeflated.amount_cont
#print axioms XuGap.WardDeflated.stepCost_cont
#print axioms XuGap.WardDeflated.chance_cont
#print axioms XuGap.WardDeflated.advance_cont

end XuGap.WardDeflated
