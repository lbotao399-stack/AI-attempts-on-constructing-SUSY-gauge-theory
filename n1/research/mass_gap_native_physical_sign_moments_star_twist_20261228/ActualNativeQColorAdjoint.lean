import XuGap.ActualNativeQColor
import XuGap.ActualNativeBandQHermitian
namespace XuGap.ActualNativeQColorAdjoint
noncomputable section
open scoped InnerProductSpace BigOperators
open XuGap.MagneticSpin947 XuGap.ActualNativeBandHaar XuGap.ActualNativeBandOperatorMoments
open XuGap.ActualNativeBandSignHaar XuGap.ActualNativeBandSignConvolution
open XuGap.ActualNativeBandQHermitian XuGap.ActualNativeQColor XuGap.ActualNativeSpinColorLift

theorem QOp_star (k:ℕ) (r:HIndex):star (QOp k r)=QOp k (-r):=by
  apply operator_ext
  intro i j
  rw [entryCLM_apply,ContinuousLinearMap.star_eq_adjoint]
  have h:=ContinuousLinearMap.adjoint_inner_right (QOp k r) (basisSpin i) (basisSpin j)
  have he:ContinuousLinearMap.adjoint (QOp k r) (basisSpin j) i=star (QOp k r (basisSpin i) j):=by
    simpa [basisSpin,EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right] using h
  rw [he,entryCLM_apply]
  have hc:=signHaar_coeff_hermitian k i j (-r)
  rw [neg_neg,←QOp_entry,←QOp_entry,entryCLM_apply,entryCLM_apply] at hc
  exact hc.symm

theorem spinLift_star (A:SOp):star (spinLift A:COp)=spinLift (star A):=by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
  rw [PiLp.inner_apply,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [spinLift_apply,spinLift_apply,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]

theorem QColor_star (k:ℕ) (r:HIndex):star (QColor k r)=QColor k (-r):=by
  unfold QColor
  rw [spinLift_star,QOp_star]

end
end XuGap.ActualNativeQColorAdjoint
#print axioms XuGap.ActualNativeQColorAdjoint.QOp_star
#print axioms XuGap.ActualNativeQColorAdjoint.spinLift_star
#print axioms XuGap.ActualNativeQColorAdjoint.QColor_star
