import XuGap.ActualNativeQuaternionicMatrix
import XuGap.ActualNativeSpectralProjection
import XuGap.ActualMagneticGraphClosure
namespace XuGap.ActualNativeQuaternionicGraph
noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualNativeQuaternionicMatrix XuGap.ActualNativeSpectralProjection
open XuGap.ActualNativePhysicalSignJ XuGap.ActualNativePhysicalSignMatrix
open XuGap.ActualMagneticGraphBound XuGap.ActualMagneticGraphProjector XuGap.ActualMagneticGraphClosure
open XuGap.ActualMagneticGraphInverse
variable {I:Type*} [Fintype I] [DecidableEq I]

theorem positiveProjection_jReal (J S:Matrix I I ℂ) (hS:S.IsHermitian)
    (hT:jReal J (spectralSign S hS)):jReal J (positiveProjection S hS):=by
  unfold positiveProjection
  have h:((1/2:ℂ))=((1/2:ℝ):ℂ):=by norm_num
  rw [h]
  exact jReal_real_smul J _ (1/2) (jReal_add J 1 _ (jReal_one J) hT)

theorem graphC_jReal (J H G:Matrix I I ℂ) (hH:jReal J H) (hG:jReal J G):
    jReal J (graphC H G):=by
  unfold graphC
  exact jReal_mul J _ H (jReal_mul J (1-H) G (jReal_sub J 1 H (jReal_one J) hH) hG) hH

theorem graphF_jReal (w:I→I→ℝ) (hw:∀ i j,1≤w i j)
    (hdiag:∀ i,w i i=1) (htri:∀ i j k,w i k≤w i j*w j k)
    (hsym:∀ i j,w i j=w j i) (J H C:Matrix I I ℂ)
    (hJ:Jᵀ= -J) (hH:jReal J H) (hC:jReal J C)
    (b:ℝ) (hb0:0≤b) (hb1:b<1) (hCr:rowBound w C b) (hCc:colBound w C b):
    jReal J (graphF H C):=by
  let E:=Cᴴ*C
  let N:=1+geomTail E
  have hw0(i j:I):0≤w i j:=zero_le_one.trans (hw i j)
  have hE:rowBound w E (b*b):=row_mul w hw0 htri Cᴴ C b b hb0 hb0 (row_adjoint w hsym C b hCc) hCr
  have hb2:b*b<1:=by nlinarith
  have hl:(1+E)*N=1:=geomTail_inverse w hw hdiag htri E (b*b) (by positivity) hb2 hE
  have hr:N*(1+E)=1:=geomTail_inverse_right w hw hdiag htri E (b*b) (by positivity) hb2 hE
  have hJ_E:jReal J E:=jReal_mul J Cᴴ C (jReal_adjoint J C hJ hC) hC
  have hN:jReal J N:=jReal_inverse J (1+E) N (jReal_add J 1 E (jReal_one J) hJ_E) hl hr
  have hB:jReal J (H+C):=jReal_add J H C hH hC
  change jReal J ((H+C)*N*(H+C)ᴴ)
  exact jReal_mul J _ _ (jReal_mul J _ _ hB hN) (jReal_adjoint J _ hJ hB)

end
end XuGap.ActualNativeQuaternionicGraph
#print axioms XuGap.ActualNativeQuaternionicGraph.positiveProjection_jReal
#print axioms XuGap.ActualNativeQuaternionicGraph.graphC_jReal
#print axioms XuGap.ActualNativeQuaternionicGraph.graphF_jReal
