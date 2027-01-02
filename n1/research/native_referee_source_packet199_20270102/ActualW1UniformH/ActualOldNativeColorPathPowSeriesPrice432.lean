import ActualOldNativeColorPathRowColPrice432
import Mathlib.Analysis.SpecificLimits.Basic
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
variable {I J Read:Type}

theorem actualOldNativeColorPathOneMatrixPrice432[DecidableEq I](i j:I×Fin 3):
    actualOldNativeColorPathMatrixPrice432 (ActualCountableColorPath.one :ActualCountableColorPath I I Read) i j=
      if i=j then 1 else 0:=by
  unfold actualOldNativeColorPathMatrixPrice432 actualOldNativeColorPathEntryPrice432
  change (∑'p:Unit, ENNReal.ofReal (1*‖(if i.1=j.1 then (1:ActualColorBlock) else 0) i.2 j.2‖))=_
  rw [tsum_fintype]
  simp only [one_mul,Fintype.sum_unique]
  by_cases h:i.1=j.1
  · rw [if_pos h]
    by_cases hc:i.2=j.2
    · have he:i=j:=Prod.ext h hc
      simp [he,Matrix.one_apply]
    · have he:i≠j:=fun e=>hc (congrArg Prod.snd e)
      simp [he,hc,Matrix.one_apply]
  · have he:i≠j:=fun e=>h (congrArg Prod.fst e)
    simp [h,he]
theorem actualOldNativeColorPathOneRowPrice432[DecidableEq I](i:I×Fin 3):
    actualOldNativeColorPathRowPrice432 (ActualCountableColorPath.one :ActualCountableColorPath I I Read) i=1:=by
  unfold actualOldNativeColorPathRowPrice432
  simp_rw [actualOldNativeColorPathOneMatrixPrice432]
  rw [tsum_eq_single i]
  · simp
  · intro j hj;simp [Ne.symm hj]
theorem actualOldNativeColorPathOneColPrice432[DecidableEq I](j:I×Fin 3):
    actualOldNativeColorPathColPrice432 (ActualCountableColorPath.one :ActualCountableColorPath I I Read) j=1:=by
  unfold actualOldNativeColorPathColPrice432
  simp_rw [actualOldNativeColorPathOneMatrixPrice432]
  rw [tsum_eq_single j]
  · simp
  · intro i hi;simp [hi]

theorem actualOldNativeColorPathPowRowPrice432[DecidableEq I](A:ActualCountableColorPath I I Read)(q:ℝ≥0∞)
    (h:∀i,actualOldNativeColorPathRowPrice432 A i≤q):
    ∀k i,actualOldNativeColorPathRowPrice432 (A.pow k) i≤q^k:=by
  intro k
  induction k with
  | zero=>intro i;simpa [ActualCountableColorPath.pow,actualOldNativeColorPathOneRowPrice432]
  | succ k ih=>
    intro i
    rw [ActualCountableColorPath.pow,pow_succ]
    exact (actualOldNativeColorPathRowMulPrice432 A (A.pow k) (q^k) ih i).trans
      (by simpa [mul_comm] using mul_le_mul_right' (h i) (q^k))

theorem actualOldNativeColorPathPowColPrice432[DecidableEq I](A:ActualCountableColorPath I I Read)(q:ℝ≥0∞)
    (h:∀j,actualOldNativeColorPathColPrice432 A j≤q):
    ∀k j,actualOldNativeColorPathColPrice432 (A.pow k) j≤q^k:=by
  intro k
  induction k with
  | zero=>intro j;simpa [ActualCountableColorPath.pow,actualOldNativeColorPathOneColPrice432]
  | succ k ih=>
    intro j
    rw [ActualCountableColorPath.pow,pow_succ']
    exact (actualOldNativeColorPathColMulPrice432 A (A.pow k) q h j).trans (mul_le_mul_left' (ih j) q)

theorem actualOldNativeColorPathSeriesEntryPrice432(c:ℕ→ℂ)(A:ℕ→ActualCountableColorPath I J Read)
    (i:I)(j:J)(u v:Fin 3):
    actualOldNativeColorPathEntryPrice432 (ActualCountableColorPath.series c A) i j u v=
      ∑'k,ENNReal.ofReal ‖c k‖*actualOldNativeColorPathEntryPrice432 (A k) i j u v:=by
  unfold actualOldNativeColorPathEntryPrice432
  change (∑'p:Σk:ℕ,(A k).Path i j,ENNReal.ofReal ((A p.1).weight i j p.2*
    ‖c p.1*(A p.1).coeff i j p.2 u v‖))=_
  rw [ENNReal.tsum_sigma']
  apply tsum_congr
  intro k
  rw [←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro p
  rw [norm_mul,←ENNReal.ofReal_mul (norm_nonneg (c k))]
  congr 1
  ring

theorem actualOldNativeColorPathSeriesRowPrice432(c:ℕ→ℂ)(A:ℕ→ActualCountableColorPath I J Read)(i:I×Fin 3):
    actualOldNativeColorPathRowPrice432 (ActualCountableColorPath.series c A) i=
      ∑'k,ENNReal.ofReal ‖c k‖*actualOldNativeColorPathRowPrice432 (A k) i:=by
  unfold actualOldNativeColorPathRowPrice432 actualOldNativeColorPathMatrixPrice432
  simp_rw [actualOldNativeColorPathSeriesEntryPrice432]
  rw [ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_left]
theorem actualOldNativeColorPathSeriesColPrice432(c:ℕ→ℂ)(A:ℕ→ActualCountableColorPath I J Read)(j:J×Fin 3):
    actualOldNativeColorPathColPrice432 (ActualCountableColorPath.series c A) j=
      ∑'k,ENNReal.ofReal ‖c k‖*actualOldNativeColorPathColPrice432 (A k) j:=by
  unfold actualOldNativeColorPathColPrice432 actualOldNativeColorPathMatrixPrice432
  simp_rw [actualOldNativeColorPathSeriesEntryPrice432]
  rw [ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_left]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeColorPathPowRowPrice432
#print axioms Step17Source.Occupied.Marked.actualOldNativeColorPathPowColPrice432
#print axioms Step17Source.Occupied.Marked.actualOldNativeColorPathSeriesRowPrice432
#print axioms Step17Source.Occupied.Marked.actualOldNativeColorPathSeriesColPrice432
