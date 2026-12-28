import XuGap.NativeMagneticJointLinkSmooth947
import XuGap.NativeActualLiftedFramePath947
import XuGap.NativeColorMatrixBridge947
namespace XuGap.NativeSignedReferenceMatrix947
noncomputable section
open scoped Matrix
open XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.NativeMagneticSampling947 XuGap.NativeMagneticJointLinkSmooth947
open XuGap.NativeActualLiftedFramePath947 XuGap.NativeActualReflectedBackLink947
open XuGap.NativeActualDeckFrame947 XuGap.MagneticMixedDerivatives947
open XuGap.NativeColorMatrixBridge947
open XuGap.ActualMagneticSignedPaths XuGap.NativeSmoothBandRealDenom947

/-- Literal matrix of the signed midpoint reference backlink.
The positive backlink matrix is the conjugate-transpose of the
same actual SU forward link; the negative is the actual shifted
forward link. This is not another choice of regulator. -/
def signedReferenceMatrix (eps h:ℝ) (x:Vec) (a:Step):NativePTransitions947.Mat:=
  if a.2 then ((forwardReferenceLink eps h a.1 x:U):NativePTransitions947.Mat)ᴴ else
    ((forwardReferenceLink eps h a.1 (x-h • e a.1):U):NativePTransitions947.Mat)

theorem signedReferenceMatrix_zero (eps:ℝ) (x:Vec) (a:Step):signedReferenceMatrix eps 0 x a=1:=by
  rcases a with ⟨i,b⟩
  cases b
  · change ((forwardReferenceLink eps 0 i (x-0 • e i):U):NativePTransitions947.Mat)=1
    exact reference_zero _ _ _
  · change ((forwardReferenceLink eps 0 i x:U):NativePTransitions947.Mat)ᴴ=1
    rw [reference_zero,Matrix.conjTranspose_one]

theorem gridVec_sub_step (n:ℕ) [NeZero n] (z:Alias) (i:Fin 4):
    gridVec n (z-pstep i)=gridVec n z-actualH n • e i:=by
  have h:=gridVec_step n (z-pstep i) i
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem actual_referenceBack_matrix_sample (n:ℕ) [NeZero n] (eps:ℝ) (z:Alias) (a:Step):
    (referenceBack n eps z a:NativePTransitions947.Mat)=
      signedReferenceMatrix eps (actualH n) (gridVec n z) a:=by
  rcases a with ⟨i,b⟩
  cases b
  · change ((forwardReferenceLink eps (actualH n) i (gridVec n (z-pstep i)):U):NativePTransitions947.Mat)=
        ((forwardReferenceLink eps (actualH n) i (gridVec n z-actualH n • e i):U):NativePTransitions947.Mat)
    rw [gridVec_sub_step]
  · change (((forwardReferenceLink eps (actualH n) i (gridVec n z))⁻¹:U):NativePTransitions947.Mat)=_
    exact unitary_inv_star _ (forwardReferenceLink_SU _ _ _ _)

end
end XuGap.NativeSignedReferenceMatrix947
#print axioms XuGap.NativeSignedReferenceMatrix947.signedReferenceMatrix_zero
#print axioms XuGap.NativeSignedReferenceMatrix947.gridVec_sub_step
#print axioms XuGap.NativeSignedReferenceMatrix947.actual_referenceBack_matrix_sample
