import ActualOldNativeRatioOccurrenceCore432
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
/-! Exact original fixed finite ratio labels are measurable in true
held coordinates; no independent fitted observer. -/
namespace Step17Source.Occupied.Marked
open Matrix MeasureTheory XuGap.ActualPhysicalWindowResidual851
open scoped Matrix BigOperators
noncomputable section
variable {G I:Type}[Fintype G][DecidableEq G][Fintype I][DecidableEq I]
variable [DecidableEq (RatioLabel G I)]
theorem actualOldNativeRatioExponentMeasurable432(A:Matrix G G ℝ)(O:NativeWindowRoster G)
    (j:G→ℝ)(β:ℂ)(g:ℝ)(loc:I↪G)(l:RatioLabel G I):
    Measurable (fun z:I→ℝ=>ratioExponent A O j β g loc z l):=by
  cases l <;> simp only [ratioExponent,ratioEndpoints,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] <;> fun_prop

theorem actualOldNativeRatioMayerProductMeasurable432(A:Matrix G G ℝ)(O:NativeWindowRoster G)
    (j:G→ℝ)(β:ℂ)(g:ℝ)(loc:I↪G)(F:Finset (RatioLabel G I)):
    Measurable (fun z:I→ℝ=>∏l∈F,(Complex.exp (ratioExponent A O j β g loc z l)-1)):=by
  induction F using Finset.induction_on with
  | empty=>simp
  | @insert l F hl ih=>
    simp_rw [Finset.prod_insert hl]
    exact ((Complex.continuous_exp.measurable.comp (actualOldNativeRatioExponentMeasurable432 A O j β g loc l)).sub measurable_const).mul ih
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioExponentMeasurable432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioMayerProductMeasurable432
