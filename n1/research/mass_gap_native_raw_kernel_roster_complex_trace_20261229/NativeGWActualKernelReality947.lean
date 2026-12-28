import XuGap.NativeGWActualGammaReality947
namespace XuGap.NativeGWActualKernelReality947
noncomputable section
set_option maxHeartbeats 1500000
open scoped BigOperators Matrix InnerProductSpace
open XuGap.ActualNativeQuaternionicMatrix XuGap.ActualNativePhysicalSignJ
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativeHalfOverlapComparator
open XuGap.ActualNativeOccupiedComparison XuGap.ActualNativeBandSpinReality
open XuGap.NativeGWActualGammaReality947

def rawJ {n:ℕ} (v:FullIndex n→ℂ):FullIndex n→ℂ:=fun i=>jSign i*star (v (jRev i))

theorem rawJ_matrix {n:ℕ} [NeZero n] (v:FullIndex n→ℂ):
    rawJ v=(jMatrix n).mulVec (fun i=>star (v i)):=by
  funext a
  rw [Matrix.mulVec,dotProduct,Finset.sum_eq_single (jRev a)]
  · simp [rawJ,jMatrix]
  · intro b hb h
    simp [jMatrix,Ne.symm h]
  · simp

theorem rawJ_twice {n:ℕ} (v:FullIndex n→ℂ):rawJ (rawJ v)=fun i=> -v i:=by
  funext i
  unfold rawJ
  rw [star_mul,star_star,jRev_rev,mul_comm (v i) (star (jSign (jRev i)))]
  change (spinSign i.2.2:ℂ)*(star (spinSign (Fin.rev i.2.2):ℂ)*v i)= -v i
  rw [show star (spinSign (Fin.rev i.2.2):ℂ)=(spinSign (Fin.rev i.2.2):ℂ) by simp]
  rw [ActualNativeQOperatorReality.spinSign_rev,Complex.ofReal_neg,←mul_assoc,mul_neg,spinSign_sq,neg_one_mul]

theorem star_mulVec {I:Type*} [Fintype I] (A:Matrix I I ℂ) (v:I→ℂ):
    (fun i=>star (A.mulVec v i))=(A.map star).mulVec (fun i=>star (v i)):=by
  funext i
  simp only [Matrix.mulVec,dotProduct,star_sum,star_mul,Matrix.map_apply]
  exact Finset.sum_congr rfl (fun j _=>mul_comm _ _)

theorem rawJ_matrix_comm {n:ℕ} [NeZero n] (A:Matrix (FullIndex n) (FullIndex n) ℂ)
    (hA:jReal (jMatrix n) A) (v:FullIndex n→ℂ):
    A.mulVec (rawJ v)=rawJ (A.mulVec v):=by
  rw [rawJ_matrix,rawJ_matrix,star_mulVec,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
  unfold jReal at hA
  rw [hA]

theorem actualOccupied_kernel_rawJ {n:ℕ} [NeZero n]
    (F:Matrix (FullIndex n) (FullIndex n) ℂ) (hF:jReal (jMatrix n) F)
    (v:FullIndex n→ℂ) (hv:(occupiedHalfOverlap n F).mulVec v=0):
    (occupiedHalfOverlap n F).mulVec (rawJ v)=0:=by
  rw [rawJ_matrix_comm _ (actualOccupied_jReal n F hF),hv]
  funext i
  simp [rawJ]

end
end XuGap.NativeGWActualKernelReality947
#print axioms XuGap.NativeGWActualKernelReality947.rawJ_matrix
#print axioms XuGap.NativeGWActualKernelReality947.rawJ_twice
#print axioms XuGap.NativeGWActualKernelReality947.star_mulVec
#print axioms XuGap.NativeGWActualKernelReality947.rawJ_matrix_comm
#print axioms XuGap.NativeGWActualKernelReality947.actualOccupied_kernel_rawJ
