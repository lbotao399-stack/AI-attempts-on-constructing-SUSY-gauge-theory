import XuGap.NativeGWOCCBinding947
import XuGap.NativeActualEucFieldCore947
namespace XuGap.NativeGWFieldChirality947
noncomputable section
open scoped Matrix InnerProductSpace
open XuGap.NativeGWOCCBinding947 XuGap.NativeGWMatrixProjection947
open XuGap.NativeActualEucFieldCore947 XuGap.NativeActualFieldFlatten947 XuGap.NativeReflectedGrid947
open XuGap.ActualNativeHalfOverlapComparator XuGap.ActualNativePhysicalSignMatrix
open XuGap.ActualNativeBandInvolution XuGap.ActualNativeQColor XuGap.ActualNativePhysicalSignComparator

theorem fieldEuc_injective {n:ℕ} [NeZero n]:Function.Injective (fieldEuc (n:=n)):=
  (fieldEucEquiv n).injective

theorem gammaMatrix_fieldEuc {n:ℕ} [NeZero n] (v:Grid n→ActualNativeQColor.SC):
    Matrix.toEuclideanLin (gammaMatrix n) (fieldEuc v)=fieldEuc (fun x=>gammaColor (v x)):=by
  ext a
  rw [Matrix.toEuclideanLin_apply]
  change (gammaMatrix n).mulVec (flattenField v) a=(gammaColor (v a.1)) a.2.1 a.2.2
  rw [gammaMatrix,Matrix.mulVec_diagonal]
  exact (gammaColor_entry (v a.1) a.2).symm

theorem actualPlus_fieldEuc_iff {n:ℕ} [NeZero n] (v:Grid n→ActualNativeQColor.SC):
    fieldEuc v∈actualPlus n ↔ ∀ x,gammaColor (v x)=v x:=by
  rw [actualPlus_mem_iff,gammaMatrix_fieldEuc]
  constructor
  · intro h x
    exact congrFun (fieldEuc_injective h) x
  · intro h
    exact congrArg fieldEuc (funext h)

theorem fieldEuc_neg {n:ℕ} [NeZero n] (v:Grid n→ActualNativeQColor.SC):
    fieldEuc (fun x=> -v x)= -fieldEuc v:=by ext a;rfl

theorem actualMinus_fieldEuc_iff {n:ℕ} [NeZero n] (v:Grid n→ActualNativeQColor.SC):
    fieldEuc v∈(actualPlus n)ᗮ ↔ ∀ x,gammaColor (v x)= -v x:=by
  rw [actualMinus_mem_iff,gammaMatrix_fieldEuc,←fieldEuc_neg]
  constructor
  · intro h x
    exact congrFun (fieldEuc_injective h) x
  · intro h
    exact congrArg fieldEuc (funext h)

theorem actualPlus_hilbert_iff {n:ℕ} [NeZero n] (v:PiLp 2 (fun _:Grid n=>ActualNativeQColor.SC)):
    fieldHilbertEuc n v∈actualPlus n ↔ ∀ x,gammaColor (v x)=v x:=by
  rw [fieldHilbertEuc_apply,actualPlus_fieldEuc_iff]
theorem actualMinus_hilbert_iff {n:ℕ} [NeZero n] (v:PiLp 2 (fun _:Grid n=>ActualNativeQColor.SC)):
    fieldHilbertEuc n v∈(actualPlus n)ᗮ ↔ ∀ x,gammaColor (v x)= -v x:=by
  rw [fieldHilbertEuc_apply,actualMinus_fieldEuc_iff]

end
end XuGap.NativeGWFieldChirality947
#print axioms XuGap.NativeGWFieldChirality947.fieldEuc_injective
#print axioms XuGap.NativeGWFieldChirality947.gammaMatrix_fieldEuc
#print axioms XuGap.NativeGWFieldChirality947.actualPlus_fieldEuc_iff
#print axioms XuGap.NativeGWFieldChirality947.fieldEuc_neg
#print axioms XuGap.NativeGWFieldChirality947.actualMinus_fieldEuc_iff
#print axioms XuGap.NativeGWFieldChirality947.actualPlus_hilbert_iff
#print axioms XuGap.NativeGWFieldChirality947.actualMinus_hilbert_iff
