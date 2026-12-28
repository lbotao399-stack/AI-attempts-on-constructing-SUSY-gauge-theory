import XuGap.NativeActualPlaquetteFundamental947
import XuGap.NativePhysicalColorTensorReality947
namespace XuGap.NativeDonorTwoLinkChord947
noncomputable section
open scoped Matrix Matrix.L2OpNorm
open XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.NativePhysicalColorTensor947 XuGap.NativePhysicalColorTensorReality947
open XuGap.NativeDonorColorBridge947 XuGap.NativeDonorColorReality947
open XuGap.NativeActualPlaquetteFundamental947 XuGap.NativeMagneticSampleOperator947

theorem donor_colorAction_norm (u:U) (hu:SU u):
    ‖colorAction (donorAd u)‖ ≤ 1:=by
  apply (colorAction_norm _).trans
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro z
  rw [donorAd_isometry u hu,one_mul]

/-- Actual original real-word adjoint action of two SU2 fundamental
links, in the same physical frame.  The constant is that of the
literal single-link donor chord, with no lattice volume factor. -/
theorem donor_colorAction_two_link (u v:U) (hu:SU u) (hv:SU v):
    ‖colorAction (donorAd u)-colorAction (donorAd v)‖ ≤
      16*‖(u:NativePTransitions947.Mat)-(v:NativePTransitions947.Mat)‖:=by
  let w:=v⁻¹*u
  have hw:SU w:=SU_mul (SU_inv hv) hu
  have hvw:v*w=u:=by simp [w]
  have hact:colorAction (donorAd u)-colorAction (donorAd v)=
      colorAction (donorAd v)*(colorAction (donorAd w)-1):=by
    rw [←hvw,donorAd_mul,colorAction_mul,mul_sub,mul_one]
  have hfund:‖(w:NativePTransitions947.Mat)-1‖ ≤
      ‖(u:NativePTransitions947.Mat)-(v:NativePTransitions947.Mat)‖:=by
    change ‖((v⁻¹:U):Mat)*(u:Mat)-1‖ ≤ _
    rw [show ((v⁻¹:U):Mat)*(u:Mat)-1=((v⁻¹:U):Mat)*((u:Mat)-(v:Mat)) by
      have hvv:((v⁻¹:U):Mat)*(v:Mat)=1:=v.inv_val
      rw [mul_sub,hvv]]
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (unitary_opNorm _ (SU_inv hv).1).le)
  rw [hact]
  calc
    _ ≤ ‖colorAction (donorAd v)‖*‖colorAction (donorAd w)-1‖:=norm_mul_le _ _
    _ ≤ ‖colorAction (donorAd w)-1‖:=mul_le_of_le_one_left (norm_nonneg _) (donor_colorAction_norm v hv)
    _ ≤ 16*‖(w:Mat)-1‖:=donor_colorAction_chord w hw
    _ ≤ _:=mul_le_mul_of_nonneg_left hfund (by norm_num)

end
end XuGap.NativeDonorTwoLinkChord947
#print axioms XuGap.NativeDonorTwoLinkChord947.donor_colorAction_norm
#print axioms XuGap.NativeDonorTwoLinkChord947.donor_colorAction_two_link
