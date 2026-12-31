import OriginalActualMixedWindowExterior432
import Mathlib.Tactic
/-! Outside the literal selected column's own window, uI disappears
even at mixed order. This exact zero retains the original (1+u)^-1
margin, including order zero. -/
noncomputable section
open Matrix
open scoped BigOperators
namespace XuGap.OriginalActualMixedExteriorOutside432
open Sprint19 ActualSelectedGramWindowBinding851 ActualPhysicalWindowResidual851
 OriginalActualMixedWindowExterior432 OriginalActualMixedPhysicalRows432
 OriginalActualMixedPhysicalRowsBudget432
variable {M:Type*} {I G R:Type} [Fintype G] [DecidableEq G] [Fintype R]

omit [Fintype G] in
theorem actual_mixedColumn_outside (w:Windows I G)(F:List M→Rows G R)(O:NativeWindowRoster G)
    (u:ℝ)(l:List M)(i j:G)(hj:j∉O.patch i):mixedWindowColumn w F O u l j i=0:=by
  simp [mixedWindowColumn,hj]

theorem actual_mixedExterior_outside (w:Windows I G)(F:List M→Rows G R)(O:NativeWindowRoster G)
    (u:ℝ)(l:List M)(i j:G)(hj:j∉O.patch i):
    mixedExteriorDefect w F O u l j i=
      ∑ k:G,splitSum (fun p q=>mixedGram w F p j k*mixedWindowColumn w F O u q k i) (splitMarks l):=by
  have hn:j≠i:=fun h=>hj (h.symm ▸ O.center i)
  unfold mixedExteriorDefect
  simp only [Matrix.one_apply,hn,if_false,ite_self,sub_zero]
  apply Finset.sum_congr rfl
  intro k _
  unfold splitSum
  congr 1
  apply List.map_congr_left
  intro p _
  change fullPrecisionJet w F u p.1 j k*mixedWindowColumn w F O u p.2 k i=
    mixedGram w F p.1 j k*mixedWindowColumn w F O u p.2 k i
  by_cases h:j=k
  · subst k
    rw [actual_mixedColumn_outside w F O u p.2 i j hj,mul_zero,mul_zero]
  · simp [fullPrecisionJet,h]

theorem actual_mixedExterior_outside_products (w:Windows I G)(F:List M→Rows G R)(O:NativeWindowRoster G)
    (u:ℝ)(l:List M)(i j:G)(hj:j∉O.patch i):
    mixedExteriorDefect w F O u l j i=
      splitSum (fun p q=>(mixedGram w F p*mixedWindowColumn w F O u q) j i) (splitMarks l):=by
  rw [actual_mixedExterior_outside w F O u l i j hj,sum_splitSum]
  rfl

end XuGap.OriginalActualMixedExteriorOutside432
#print axioms XuGap.OriginalActualMixedExteriorOutside432.actual_mixedColumn_outside
#print axioms XuGap.OriginalActualMixedExteriorOutside432.actual_mixedExterior_outside
#print axioms XuGap.OriginalActualMixedExteriorOutside432.actual_mixedExterior_outside_products
