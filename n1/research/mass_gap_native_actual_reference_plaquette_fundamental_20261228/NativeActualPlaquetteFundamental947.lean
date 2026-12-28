import XuGap.NativeActualPlaquetteRoute947
import XuGap.NativeDonorAdjointChord947
namespace XuGap.NativeActualPlaquetteFundamental947
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
open XuGap.NativeActualPlaquetteGeometry947 XuGap.NativeActualPlaquetteRoute947
open XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.NativeActualLiftedFramePath947 XuGap.NativeActualReflectedBackLink947
open XuGap.NativeReflectedGrid947 XuGap.NativeReflectedDeck947
open XuGap.NativeSignedReferenceBounds947 XuGap.NativeDonorAdjointChord947
open XuGap.NativeDonorColorBridge947 XuGap.NativePhysicalColorTensor947
open XuGap.ActualMagneticSignedPaths
export XuGap.NativeActualPlaquetteGeometry947 (actualH_bounds gridVec_representative_bound signed_gridVec_shift_bound reference_back_cancel plaquetteWord plaquetteWord_zero reference_plaquette_factor)

theorem reference_plaquette_uniform_fundamental (eps:ℝ):
    ∃ C:ℝ,0≤C ∧ ∀ (n:ℕ) [NeZero n],∀ x:Grid n,∀ a b:Step,
      ‖((referenceBackWord n eps (representative x) (plaquetteWord a b):U):NativePTransitions947.Mat)-1‖≤C*(actualH n)^2:=by
  obtain ⟨D,hD,hNear,hDiff⟩:=signedReferenceMatrix_bounds eps 2 (by norm_num)
  refine ⟨2*D+2*D^2,by positivity,?_⟩
  intro n inst x a b
  exact reference_plaquette_fundamental_fixed n eps D hD hNear hDiff x a b

theorem donor_colorAction_chord (u:U) (hu:SU u):
    ‖colorAction (donorAd u)-1‖≤16*‖(u:NativePTransitions947.Mat)-1‖:=by
  have he:colorAction (donorAd u)-1=colorAction (donorAd u-1):=by
    apply ContinuousLinearMap.ext
    intro v
    apply PiLp.ext
    intro i
    apply PiLp.ext
    intro j
    change colorAction (donorAd u) v i j-v i j=colorAction (donorAd u-1) v i j
    rw [colorAction_entry,colorAction_entry]
    rfl
  rw [he]
  exact (colorAction_norm _).trans (donorAd_chord u hu)


end
end XuGap.NativeActualPlaquetteFundamental947
#print axioms XuGap.NativeActualPlaquetteFundamental947.reference_plaquette_uniform_fundamental
#print axioms XuGap.NativeActualPlaquetteFundamental947.donor_colorAction_chord
