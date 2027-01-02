import ActualOldNativeColorPathRowColPrice432
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
variable {I J Read:Type}

theorem actualOldNativeColorPathScaleEntryPrice432(z:ℂ)(A:ActualCountableColorPath I J Read)(i:I)(j:J)(c d:Fin 3):
    actualOldNativeColorPathEntryPrice432 (A.scale z) i j c d=
      ENNReal.ofReal ‖z‖*actualOldNativeColorPathEntryPrice432 A i j c d:=by
  unfold actualOldNativeColorPathEntryPrice432
  change (∑'p:A.Path i j,ENNReal.ofReal (A.weight i j p*‖z*A.coeff i j p c d‖))=_
  rw [←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro p
  rw [norm_mul,←ENNReal.ofReal_mul (norm_nonneg z)]
  congr 1
  ring
theorem actualOldNativeColorPathScaleRowPrice432(z:ℂ)(A:ActualCountableColorPath I J Read)(i:I×Fin 3):
    actualOldNativeColorPathRowPrice432 (A.scale z) i=
      ENNReal.ofReal ‖z‖*actualOldNativeColorPathRowPrice432 A i:=by
  unfold actualOldNativeColorPathRowPrice432 actualOldNativeColorPathMatrixPrice432
  simp_rw [actualOldNativeColorPathScaleEntryPrice432,ENNReal.tsum_mul_left]
theorem actualOldNativeColorPathScaleColPrice432(z:ℂ)(A:ActualCountableColorPath I J Read)(j:J×Fin 3):
    actualOldNativeColorPathColPrice432 (A.scale z) j=
      ENNReal.ofReal ‖z‖*actualOldNativeColorPathColPrice432 A j:=by
  unfold actualOldNativeColorPathColPrice432 actualOldNativeColorPathMatrixPrice432
  simp_rw [actualOldNativeColorPathScaleEntryPrice432,ENNReal.tsum_mul_left]
theorem actualOldNativeColorPathAddEntryPrice432(A B:ActualCountableColorPath I J Read)(i:I)(j:J)(c d:Fin 3):
    actualOldNativeColorPathEntryPrice432 (A.add B) i j c d=
      actualOldNativeColorPathEntryPrice432 A i j c d+actualOldNativeColorPathEntryPrice432 B i j c d:=by
  unfold actualOldNativeColorPathEntryPrice432
  exact Summable.tsum_sum ENNReal.summable ENNReal.summable
theorem actualOldNativeColorPathAddRowPrice432(A B:ActualCountableColorPath I J Read)(i:I×Fin 3):
    actualOldNativeColorPathRowPrice432 (A.add B) i=
      actualOldNativeColorPathRowPrice432 A i+actualOldNativeColorPathRowPrice432 B i:=by
  unfold actualOldNativeColorPathRowPrice432 actualOldNativeColorPathMatrixPrice432
  simp_rw [actualOldNativeColorPathAddEntryPrice432,ENNReal.tsum_add]
theorem actualOldNativeColorPathAddColPrice432(A B:ActualCountableColorPath I J Read)(j:J×Fin 3):
    actualOldNativeColorPathColPrice432 (A.add B) j=
      actualOldNativeColorPathColPrice432 A j+actualOldNativeColorPathColPrice432 B j:=by
  unfold actualOldNativeColorPathColPrice432 actualOldNativeColorPathMatrixPrice432
  simp_rw [actualOldNativeColorPathAddEntryPrice432,ENNReal.tsum_add]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeColorPathScaleRowPrice432
#print axioms Step17Source.Occupied.Marked.actualOldNativeColorPathScaleColPrice432
#print axioms Step17Source.Occupied.Marked.actualOldNativeColorPathAddRowPrice432
#print axioms Step17Source.Occupied.Marked.actualOldNativeColorPathAddColPrice432
