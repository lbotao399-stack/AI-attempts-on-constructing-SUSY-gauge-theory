import D4Bridge.NativeTensor
import XuGap.ActualNativeSpinVariation

/-! Transport a homogeneous row to the graded native core. The same zero
row is evaluated using the identity operator and the grading. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}

    {ι L : Type*} [Group L] [TopologicalSpace L]
    (X : ContinuumSector S L ι) (a : ι) (e : ℕ → ℝ)
    (U : Ultrafilter ℕ) (he : ∀ i, 0 < e i)
    (F : ℕ → Module.End ℂ S.resolution.smooth) (R : OriginalRowModel S e he F)

private theorem negate_row {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A : Module.End ℂ V) : (-1 : ℂ) • A = -A := by
  apply LinearMap.ext
  intro v
  exact neg_one_smul ℂ (A v)

omit [CompleteSpace H] in
theorem row_balance (A : ActualDiagonalOp S e) (z : ℂ)
    (h : ∀ i, A.F i * F i + z • (F i * A.F i) = 0) :
    A.native he U * (actualRowRapid U S e he F R).linear _ +
      z • ((actualRowRapid U S e he F R).linear _ * A.native he U) = 0 := by
  let Z := actualDiagonalZero S e he
  let D := actualOriginalRowModel_fromRawEq13 S e he Z.F Z.degree Z.raw
  have h0 := actualDiagonal_mixed_native U S e he (actualDiagonalOne S e he)
    F Z.F R D (-1) (by
      intro i
      change (1 : Module.End ℂ S.resolution.smooth) * F i + (-1 : ℂ) • (F i * 1) = 0
      rw [one_mul,mul_one,negate_row,add_neg_cancel])
  rw [actualDiagonalOne_native,one_mul,mul_one,negate_row,add_neg_cancel] at h0
  exact (actualDiagonal_mixed_native U S e he A F Z.F R D z h).trans h0.symm

theorem row_parity (p : Bool)
    (h : ∀ i, X.fields.grade.core * F i = if p then -(F i * X.fields.grade.core)
      else F i * X.fields.grade.core) :
    (actualNativeGrading X e he U).core * (actualRowRapid U S e he F R).linear _ =
      if p then -((actualRowRapid U S e he F R).linear _ * (actualNativeGrading X e he U).core)
      else (actualRowRapid U S e he F R).linear _ * (actualNativeGrading X e he U).core := by
  rw [actualNativeGrading_core]
  have hh := row_balance e U he F R (actualGradeOp X e he)
    (if p then 1 else -1) (by
      intro i
      change X.fields.grade.core * F i +
        (if p then 1 else -1 : ℂ) • (F i * X.fields.grade.core) = 0
      rw [h i]
      cases p
      · rw [if_neg Bool.false_ne_true,if_neg Bool.false_ne_true,negate_row,add_neg_cancel]
      · rw [if_pos rfl,if_pos rfl,one_smul,neg_add_cancel])
  cases p
  · rw [if_neg Bool.false_ne_true,negate_row] at hh
    exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact hh)
  · rw [if_pos rfl,one_smul] at hh
    exact eq_neg_of_add_eq_zero_left hh

#print axioms XuGap.NativeSchwartz.row_balance
#print axioms XuGap.NativeSchwartz.row_parity
end XuGap.NativeSchwartz
