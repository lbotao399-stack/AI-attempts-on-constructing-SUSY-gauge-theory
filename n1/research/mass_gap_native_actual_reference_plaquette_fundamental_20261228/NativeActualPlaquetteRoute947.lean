import XuGap.NativeActualPlaquetteGeometry947
import XuGap.NativeSignedReferenceBounds947
import XuGap.NativeSmoothSignedCorner947
import XuGap.NativeMagneticSampleOperator947
namespace XuGap.NativeActualPlaquetteRoute947
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
open XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.NativeActualPlaquetteGeometry947 XuGap.NativeActualLiftedFramePath947
open XuGap.NativeActualReflectedBackLink947 XuGap.NativeActualDeckFrame947
open XuGap.NativeSignedReferenceMatrix947 XuGap.NativeSignedReferenceBounds947
open XuGap.NativeSmoothSignedCorner947 XuGap.NativeMagneticSampleOperator947
open XuGap.NativeReflectedGrid947 XuGap.NativeReflectedDeck947 XuGap.NativeSmoothBandRealDenom947
open XuGap.ActualMagneticSignedPaths

def compactNear (eps D:ℝ):Prop:=
  ∀ h:ℝ,0≤h→h≤1→∀ x:Vec,‖x‖≤2→∀ a:Step,
    ‖signedReferenceMatrix eps h x a-1‖≤D*h

def compactDifference (eps D:ℝ):Prop:=
  ∀ h:ℝ,0≤h→h≤1→∀ x y:Vec,‖x‖≤2→‖y‖≤2→‖x-y‖≤h→∀ a:Step,
    ‖signedReferenceMatrix eps h x a-signedReferenceMatrix eps h y a‖≤D*h^2

theorem shifted_reference_position_bound (n:ℕ) [NeZero n] (x:Grid n) (a:Step):
    ‖gridVec n (representative x+stepVector a)‖≤2:=by
  have h:=signed_gridVec_shift_bound n (representative x) a
  have ht:=norm_add_le (gridVec n (representative x+stepVector a)-gridVec n (representative x)) (gridVec n (representative x))
  rw [sub_add_cancel] at ht
  have hz:=gridVec_representative_bound n x
  have hH:actualH n≤1:=(actualH_bounds n).2
  linarith

theorem referenceBack_near_bound (n:ℕ) [NeZero n] (eps D:ℝ)
    (hNear:compactNear eps D) (x:Grid n) (a:Step):
    ‖((referenceBack n eps (representative x) a:U):NativePTransitions947.Mat)-1‖≤D*actualH n:=by
  rw [actual_referenceBack_matrix_sample]
  exact hNear (actualH n) (actualH_bounds n).1 (actualH_bounds n).2 _
    ((gridVec_representative_bound n x).trans (by norm_num)) a

theorem referenceBack_shift_difference (n:ℕ) [NeZero n] (eps D:ℝ)
    (hDiff:compactDifference eps D) (x:Grid n) (a b:Step):
    ‖((referenceBack n eps (representative x+stepVector b) a:U):NativePTransitions947.Mat)-
      ((referenceBack n eps (representative x) a:U):NativePTransitions947.Mat)‖≤D*(actualH n)^2:=by
  rw [actual_referenceBack_matrix_sample,actual_referenceBack_matrix_sample]
  exact hDiff (actualH n) (actualH_bounds n).1 (actualH_bounds n).2 _ _
    (shifted_reference_position_bound n x b) ((gridVec_representative_bound n x).trans (by norm_num))
    (signed_gridVec_shift_bound n (representative x) b) a

def referenceRoute (n:ℕ) (eps:ℝ) (z:Alias) (a b:Step):U:=
  referenceBack n eps z a*referenceBack n eps (z+stepVector a) b

theorem referenceRoute_SU (n:ℕ) (eps:ℝ) (z:Alias) (a b:Step):
    SU (referenceRoute n eps z a b):=SU_mul (referenceBack_SU _ _ _ _) (referenceBack_SU _ _ _ _)

/-- The exact two original reference routes around the same short
corner in the actual lifted integer chart, not a separately
chosen periodic path. -/
theorem reference_route_corner_bound (n:ℕ) [NeZero n] (eps D:ℝ) (hD:0≤D)
    (hNear:compactNear eps D) (hDiff:compactDifference eps D)
    (x:Grid n) (a b:Step):
    ‖((referenceRoute n eps (representative x) a b:U):NativePTransitions947.Mat)-
      ((referenceRoute n eps (representative x) b a:U):NativePTransitions947.Mat)‖≤(2*D+2*D^2)*(actualH n)^2:=by
  let z:=representative x
  let A:U:=referenceBack n eps z a
  let B:U:=referenceBack n eps z b
  let A':U:=referenceBack n eps (z+stepVector b) a
  let B':U:=referenceBack n eps (z+stepVector a) b
  have hA:SU A:=referenceBack_SU _ _ _ _
  have hB:SU B:=referenceBack_SU _ _ _ _
  have ha:‖(A:NativePTransitions947.Mat)-1‖≤D*actualH n:=referenceBack_near_bound n eps D hNear x a
  have hb:‖(B:NativePTransitions947.Mat)-1‖≤D*actualH n:=referenceBack_near_bound n eps D hNear x b
  have hA':‖(A:NativePTransitions947.Mat)-(A':NativePTransitions947.Mat)‖≤D*(actualH n)^2:=by
    rw [norm_sub_rev]
    exact referenceBack_shift_difference n eps D hDiff x a b
  have hB':‖(B':NativePTransitions947.Mat)-(B:NativePTransitions947.Mat)‖≤D*(actualH n)^2:=
    referenceBack_shift_difference n eps D hDiff x b a
  change ‖(A:NativePTransitions947.Mat)*(B':NativePTransitions947.Mat)-
    (B:NativePTransitions947.Mat)*(A':NativePTransitions947.Mat)‖≤_
  exact smooth_signed_corner _ _ _ _ (actualH n) D (actualH_bounds n).1 hD
    (unitary_opNorm _ hA.1).le (unitary_opNorm _ hB.1).le ha hb hA' hB'

theorem reference_plaquette_fundamental_fixed (n:ℕ) [NeZero n] (eps D:ℝ) (hD:0≤D)
    (hNear:compactNear eps D) (hDiff:compactDifference eps D)
    (x:Grid n) (a b:Step):
    ‖((referenceBackWord n eps (representative x) (plaquetteWord a b):U):NativePTransitions947.Mat)-1‖≤(2*D+2*D^2)*(actualH n)^2:=by
  let P:=referenceRoute n eps (representative x) a b
  let Q:=referenceRoute n eps (representative x) b a
  have hQ:SU Q:=referenceRoute_SU _ _ _ _ _
  have hcorner:=reference_route_corner_bound n eps D hD hNear hDiff x a b
  have hP:referenceBackWord n eps (representative x) (plaquetteWord a b)=P*Q⁻¹:=
    reference_plaquette_factor n eps (representative x) a b
  rw [hP]
  change ‖(P:NativePTransitions947.Mat)*((Q⁻¹:U):NativePTransitions947.Mat)-1‖≤_
  exact smooth_signed_loop _ (Q:NativePTransitions947.Mat) ((Q⁻¹:U):NativePTransitions947.Mat)
    _ Q.val_inv (unitary_opNorm _ (SU_inv hQ).1).le hcorner

end
end XuGap.NativeActualPlaquetteRoute947
#print axioms XuGap.NativeActualPlaquetteRoute947.shifted_reference_position_bound
#print axioms XuGap.NativeActualPlaquetteRoute947.referenceBack_near_bound
#print axioms XuGap.NativeActualPlaquetteRoute947.referenceBack_shift_difference
#print axioms XuGap.NativeActualPlaquetteRoute947.referenceRoute_SU
#print axioms XuGap.NativeActualPlaquetteRoute947.reference_route_corner_bound
#print axioms XuGap.NativeActualPlaquetteRoute947.reference_plaquette_fundamental_fixed
