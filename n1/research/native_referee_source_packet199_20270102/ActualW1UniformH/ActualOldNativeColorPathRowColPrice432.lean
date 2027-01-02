import ActualOldNativeColorPathProductPrice432
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
variable {I J K Read:Type}

def actualOldNativeColorPathRowPrice432(A:ActualCountableColorPath I J Read)(i:I×Fin 3):ℝ≥0∞:=
  ∑'j:J×Fin 3,actualOldNativeColorPathMatrixPrice432 A i j
def actualOldNativeColorPathColPrice432(A:ActualCountableColorPath I J Read)(j:J×Fin 3):ℝ≥0∞:=
  ∑'i:I×Fin 3,actualOldNativeColorPathMatrixPrice432 A i j

theorem actualOldNativeColorPathMatrixMulPrice432(A:ActualCountableColorPath I J Read)
    (B:ActualCountableColorPath J K Read)(i:I×Fin 3)(k:K×Fin 3):
    actualOldNativeColorPathMatrixPrice432 (A.mul B) i k≤
      ∑'j:J×Fin 3,actualOldNativeColorPathMatrixPrice432 A i j*actualOldNativeColorPathMatrixPrice432 B j k:=by
  unfold actualOldNativeColorPathMatrixPrice432
  rw [ENNReal.tsum_prod']
  apply (actualOldNativeColorPathProductPrice432 A B i.1 k.1 i.2 k.2).trans
  apply le_of_eq
  apply tsum_congr
  intro j
  exact (tsum_fintype _).symm

theorem actualOldNativeColorPathRowMulPrice432(A:ActualCountableColorPath I J Read)
    (B:ActualCountableColorPath J K Read)(b:ℝ≥0∞)
    (hb:∀j,actualOldNativeColorPathRowPrice432 B j≤b)(i:I×Fin 3):
    actualOldNativeColorPathRowPrice432 (A.mul B) i≤actualOldNativeColorPathRowPrice432 A i*b:=by
  unfold actualOldNativeColorPathRowPrice432
  calc
    _≤∑'k:K×Fin 3,∑'j:J×Fin 3,actualOldNativeColorPathMatrixPrice432 A i j*
        actualOldNativeColorPathMatrixPrice432 B j k:=
      ENNReal.tsum_le_tsum (actualOldNativeColorPathMatrixMulPrice432 A B i)
    _=∑'j:J×Fin 3,actualOldNativeColorPathMatrixPrice432 A i j*
        actualOldNativeColorPathRowPrice432 B j:=by
      rw [ENNReal.tsum_comm]
      simp only [ENNReal.tsum_mul_left,actualOldNativeColorPathRowPrice432]
    _≤_:=by
      rw [←ENNReal.tsum_mul_right]
      exact ENNReal.tsum_le_tsum (fun j=>mul_le_mul_left' (hb j) _)

theorem actualOldNativeColorPathColMulPrice432(A:ActualCountableColorPath I J Read)
    (B:ActualCountableColorPath J K Read)(a:ℝ≥0∞)
    (ha:∀j,actualOldNativeColorPathColPrice432 A j≤a)(k:K×Fin 3):
    actualOldNativeColorPathColPrice432 (A.mul B) k≤a*actualOldNativeColorPathColPrice432 B k:=by
  unfold actualOldNativeColorPathColPrice432
  calc
    _≤∑'i:I×Fin 3,∑'j:J×Fin 3,actualOldNativeColorPathMatrixPrice432 A i j*
        actualOldNativeColorPathMatrixPrice432 B j k:=
      ENNReal.tsum_le_tsum (fun i=>actualOldNativeColorPathMatrixMulPrice432 A B i k)
    _=∑'j:J×Fin 3,actualOldNativeColorPathColPrice432 A j*
        actualOldNativeColorPathMatrixPrice432 B j k:=by
      rw [ENNReal.tsum_comm]
      simp only [ENNReal.tsum_mul_right,actualOldNativeColorPathColPrice432]
    _≤_:=by
      rw [←ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum (fun j=>mul_le_mul_right' (ha j) _)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeColorPathRowMulPrice432
#print axioms Step17Source.Occupied.Marked.actualOldNativeColorPathColMulPrice432
