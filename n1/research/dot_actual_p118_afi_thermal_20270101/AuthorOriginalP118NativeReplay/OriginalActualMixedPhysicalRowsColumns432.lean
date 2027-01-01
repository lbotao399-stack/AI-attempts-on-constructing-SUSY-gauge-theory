import OriginalActualMixedPhysicalRowsBudget432
import Mathlib.Tactic
noncomputable section
open Matrix
open scoped BigOperators
namespace XuGap.OriginalActualMixedPhysicalRowsColumns432
open Sprint19 ActualFullGramWeighted851 ActualPrincipalPathPower851
 OriginalActualMixedPhysicalRows432 OriginalActualMixedPhysicalRowsWeighted432
 OriginalActualMixedPhysicalRowsBudget432
variable {M:Type*}
theorem splitSum_swap (F:List M→List M→ℝ) (l:List M):
    splitSum F (splitMarks l)=splitSum (fun u v=>F v u) (splitMarks l):=by
  induction l generalizing F with
  | nil=>rfl
  | cons a l ih=>
    simp only [splitMarks,splitSum_cons_mark]
    rw [ih (fun u v=>F (a::u) v+F u (a::v))]
    exact le_antisymm (splitSum_mono _ _ _ fun p _=>by simp [add_comm])
      (splitSum_mono _ _ _ fun p _=>by simp [add_comm])

variable {I G R:Type} [Fintype G] [DecidableEq G] [Fintype R]
omit [Fintype G] in
theorem actual_mixed_gram_symmetric (w:Windows I G) (F:List M→Rows G R) (l:List M)
    (x y:G):mixedGram w F l x y=mixedGram w F l y x:=by
  unfold mixedGram
  congr 1
  · apply Finset.sum_congr rfl
    intro r _
    rw [splitSum_swap]
    simp_rw [mul_comm (w.coeff (F _) r x)]
  · by_cases he:x=y
    · subst y
      rfl
    · simp [he,Ne.symm he]

theorem actual_mixed_columns (w:Windows I G) (F:List M→Rows G R) (l:List M)
    (d:G→G→ℝ) (ρ:ℝ) (B:G→ℝ)
    (hsym:∀x y,d x y=d y x)
    (hrow:∀x,∑y:G,weightAbs d ρ (mixedGram w F l) x y≤B x) (x:G):
    ∑y:G,weightAbs d ρ (mixedGram w F l) y x≤B x:=by
  calc
    _=∑y:G,weightAbs d ρ (mixedGram w F l) x y:=by
      apply Finset.sum_congr rfl
      intro y _
      unfold weightAbs
      rw [actual_mixed_gram_symmetric w F l y x,hsym y x]
    _≤_:=hrow x

end XuGap.OriginalActualMixedPhysicalRowsColumns432
#print axioms XuGap.OriginalActualMixedPhysicalRowsColumns432.splitSum_swap
#print axioms XuGap.OriginalActualMixedPhysicalRowsColumns432.actual_mixed_gram_symmetric
#print axioms XuGap.OriginalActualMixedPhysicalRowsColumns432.actual_mixed_columns
