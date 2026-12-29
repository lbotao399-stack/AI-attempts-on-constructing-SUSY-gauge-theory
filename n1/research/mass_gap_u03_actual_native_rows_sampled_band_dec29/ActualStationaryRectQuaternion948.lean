import XuGap.ActualNativeQuaternionicMatrix

/-! Actual rectangular transfer is spin-blind but maps different
finite spin/color spaces. Keep both actual antiunitaries rather than
identifying the source and target dimensions. -/
noncomputable section
namespace XuGap.ActualStationaryRectQuaternion948
open scoped Matrix BigOperators
open Matrix
open XuGap.ActualNativeQuaternionicMatrix XuGap.ActualNativeSpectralReality
variable {I J K:Type*} [Fintype I] [Fintype J] [Fintype K]

def realRect (Ji:Matrix I I ℂ) (Jj:Matrix J J ℂ) (A:Matrix I J ℂ):Prop :=
  A*Jj=Ji*A.map star

theorem real_rect_mul (Ji:Matrix I I ℂ) (Jj:Matrix J J ℂ) (Jk:Matrix K K ℂ)
    (A:Matrix I J ℂ) (B:Matrix J K ℂ)
    (ha:realRect Ji Jj A) (hb:realRect Jj Jk B) :
    realRect Ji Jk (A*B) := by
  unfold realRect at *
  have hm:(A*B).map star=A.map star*B.map star:=by
    exact Matrix.map_mul (f:=starRingEnd ℂ)
  rw [Matrix.mul_assoc,hb,←Matrix.mul_assoc A Jj,ha,Matrix.mul_assoc,hm]

theorem real_rect_adj (Ji:Matrix I I ℂ) (Jj:Matrix J J ℂ)
    (A:Matrix I J ℂ) (hi:Jiᵀ= -Ji) (hj:Jjᵀ= -Jj) (ha:realRect Ji Jj A):
    realRect Jj Ji Aᴴ := by
  unfold realRect at *
  have h:=congrArg Matrix.transpose ha
  rw [Matrix.transpose_mul,Matrix.transpose_mul,hi,hj] at h
  have e2:(Aᴴ).map star=Aᵀ:=by ext i j; change star (star (A j i))=A j i; exact star_star _
  have hh: -(Jj*Aᵀ)= -(Aᴴ*Ji) := by simpa only [Matrix.neg_mul,Matrix.mul_neg] using h
  rw [e2]
  exact (neg_inj.mp hh).symm

theorem actual_gram_real (Ji:Matrix I I ℂ) (Jj:Matrix J J ℂ)
    (D:Matrix I J ℂ) (P:Matrix J J ℂ)
    (hi:Jiᵀ= -Ji) (hj:Jjᵀ= -Jj)
    (hD:realRect Ji Jj D) (hP:jReal Jj P):
    jReal Ji (D*P*Dᴴ) :=
  real_rect_mul Ji Jj Ji _ _ (real_rect_mul Ji Jj Jj D P hD hP)
    (real_rect_adj Ji Jj D hi hj hD)

theorem actual_rect_output_real (Ji:Matrix I I ℂ) (Jj:Matrix J J ℂ)
    (D:Matrix I J ℂ) (Q:Matrix I I ℂ) (H:Matrix J J ℂ)
    [DecidableEq J] (hi:Jiᵀ= -Ji) (hj:Jjᵀ= -Jj)
    (hD:realRect Ji Jj D) (hQ:jReal Ji Q) (hH:jReal Jj H):
    jReal Jj ((1-H)*(Dᴴ*Q*D)*H) := by
  have hMid:jReal Jj (Dᴴ*Q*D):=
    real_rect_mul Jj Ji Jj _ _ (real_rect_mul Jj Ji Ji _ _ (real_rect_adj Ji Jj D hi hj hD) hQ) hD
  exact jReal_mul Jj _ _ (jReal_mul Jj _ _ (jReal_sub Jj _ _ (jReal_one Jj) hH) hMid) hH

end XuGap.ActualStationaryRectQuaternion948
end

#print axioms XuGap.ActualStationaryRectQuaternion948.real_rect_mul
#print axioms XuGap.ActualStationaryRectQuaternion948.real_rect_adj
#print axioms XuGap.ActualStationaryRectQuaternion948.actual_gram_real
#print axioms XuGap.ActualStationaryRectQuaternion948.actual_rect_output_real
