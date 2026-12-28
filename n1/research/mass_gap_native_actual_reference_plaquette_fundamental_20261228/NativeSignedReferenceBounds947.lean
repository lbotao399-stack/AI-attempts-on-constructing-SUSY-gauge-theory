import XuGap.NativeSignedReferenceMatrixSmooth947
import XuGap.NativeCompactLinkParameter947
import XuGap.NativeMagneticSampleOperator947
namespace XuGap.NativeSignedReferenceBounds947
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
open XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.NativeSignedReferenceMatrix947 XuGap.NativeSignedReferenceMatrixSmooth947 XuGap.NativeCompactLinkParameter947
open XuGap.NativeMagneticSampleOperator947 XuGap.ActualMagneticSignedPaths

/-- One finite constant for the actual eight signed reference link
types on the physical lifted position cube. Both near-identity and
shifted-reference difference bounds are true operator norm bounds;
compact true C² is exactly the same sampled link. -/
theorem signedReferenceMatrix_bounds (eps R:ℝ) (hR:0≤R):
    ∃ C:ℝ,0≤C ∧
      (∀ h:ℝ,0≤h→h≤1→∀ x:Vec,‖x‖≤R→∀ a:Step,
        ‖signedReferenceMatrix eps h x a-1‖≤C*h) ∧
      (∀ h:ℝ,0≤h→h≤1→∀ x y:Vec,‖x‖≤R→‖y‖≤R→‖x-y‖≤h→∀ a:Step,
        ‖signedReferenceMatrix eps h x a-
          signedReferenceMatrix eps h y a‖≤C*h^2):=by
  let I:=Step×Fin 2×Fin 2
  let f (a:I) (p:ℝ×Vec):ℂ:=signedReferenceMatrix eps p.1 p.2 a.1 a.2.1 a.2.2
  have hf(a:I):ContDiff ℝ 2 (f a):=signedReferenceMatrix_coordinate_smooth eps 2 a.1 a.2.1 a.2.2
  have hzero (a:I)(x:Vec):f a (0,x)=(1:NativePTransitions947.Mat) a.2.1 a.2.2:=by simp [f,signedReferenceMatrix_zero]
  have hbound(a:I):∃ C:ℝ,0≤C ∧
      (∀ h:ℝ,0≤h→h≤1→∀ x:Vec,‖x‖≤R→‖f a (h,x)-(1:NativePTransitions947.Mat) a.2.1 a.2.2‖≤C*h) ∧
      (∀ h:ℝ,0≤h→h≤1→∀ x y:Vec,‖x‖≤R→‖y‖≤R→‖x-y‖≤h→‖f a (h,x)-f a (h,y)‖≤C*h^2):=
    compact_link_parameter (f a) (hf a) _ (hzero a) R hR
  choose C hC h1 h2 using hbound
  let C0:ℝ:=∑ a:I,C a
  have hC0:0≤C0:=Finset.sum_nonneg (fun a _=>hC a)
  have hle(a:I):C a≤C0:=Finset.single_le_sum (fun b _=>hC b) (Finset.mem_univ a)
  refine ⟨4*C0,by positivity,?_,?_⟩
  · intro h hh hh1 x hx a
    have hB:∀ i j:Fin 2,‖(signedReferenceMatrix eps h x a-1) i j‖≤C0*h:=by
      intro i j
      have he:=h1 (a,i,j) h hh hh1 x hx
      exact he.trans (mul_le_mul_of_nonneg_right (hle (a,i,j)) hh)
    exact (entry_opNorm _ (C0*h) (by positivity) hB).trans_eq (by ring)
  · intro h hh hh1 x y hx hy hxy a
    have hB:∀ i j:Fin 2,‖(signedReferenceMatrix eps h x a-
        signedReferenceMatrix eps h y a) i j‖≤C0*h^2:=by
      intro i j
      have he:=h2 (a,i,j) h hh hh1 x y hx hy hxy
      exact he.trans (mul_le_mul_of_nonneg_right (hle (a,i,j)) (sq_nonneg h))
    exact (entry_opNorm _ (C0*h^2) (by positivity) hB).trans_eq (by ring)

end
end XuGap.NativeSignedReferenceBounds947
#print axioms XuGap.NativeSignedReferenceBounds947.signedReferenceMatrix_bounds
