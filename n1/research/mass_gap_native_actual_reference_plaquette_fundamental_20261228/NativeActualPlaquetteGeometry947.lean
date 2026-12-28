import XuGap.NativeSignedReferenceMatrix947
import XuGap.NativeActualWordBackCancellation947
namespace XuGap.NativeActualPlaquetteGeometry947
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
open XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.NativeActualLiftedFramePath947 XuGap.NativeActualReflectedBackLink947
open XuGap.NativeActualDeckFrame947 XuGap.NativeActualWordBackCancellation947
open XuGap.NativeSignedReferenceMatrix947

open XuGap.NativeReflectedGrid947 XuGap.NativeReflectedDeck947 XuGap.NativeSmoothBandRealDenom947
open XuGap.ActualMagneticSignedPaths XuGap.ActualMagneticPathTransport
open XuGap.ActualNativeFinitePath XuGap.NativeMagneticSampling947

theorem actualH_bounds (n:ℕ) [NeZero n]:0≤actualH n ∧ actualH n≤1:=by
  have hn:1≤(n:ℝ):=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  constructor
  · unfold actualH;positivity
  · unfold actualH
    exact (div_le_iff₀ (by linarith :0<(n:ℝ))).mpr (by linarith)

theorem gridVec_representative_bound (n:ℕ) [NeZero n] (x:Grid n):
    ‖gridVec n (representative x)‖≤1:=by
  rw [pi_norm_le_iff_of_nonneg (by norm_num:0≤(1:ℝ))]
  intro i
  change ‖((x i).val:ℝ)/(n:ℝ)‖≤1
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n))).mpr
    (by rw [one_mul];exact_mod_cast (x i).val_lt.le)

theorem signed_gridVec_shift_bound (n:ℕ) [NeZero n] (z:Alias) (a:Step):
    ‖gridVec n (z+stepVector a)-gridVec n z‖≤actualH n:=by
  have hh:0≤actualH n:=(actualH_bounds n).1
  rw [pi_norm_le_iff_of_nonneg hh]
  intro i
  have hs:|(stepVector a i:ℝ)|≤1:=by
    rcases a with ⟨j,b⟩
    by_cases hij:i=j <;> cases b <;> simp [stepVector,Pi.single_apply,hij]
  change ‖(((z i+stepVector a i:ℤ):ℝ)/(n:ℝ))-z i/(n:ℝ)‖≤_
  push_cast
  rw [add_div,add_sub_cancel_left,Real.norm_eq_abs,abs_div,abs_of_nonneg (show 0≤(n:ℝ) by positivity)]
  unfold actualH
  exact div_le_div_of_nonneg_right hs (show 0≤(n:ℝ) by positivity)

theorem reference_back_cancel (n:ℕ) (eps:ℝ) (z:Alias) (a:Step):
    referenceBack n eps z a*referenceBack n eps (z+stepVector a) (opposite a)=1:=by
  rcases a with ⟨i,b⟩
  cases b
  · have hv:stepVector (i,false)= -pstep i:=signed_step_opposite (i,true)
    simp only [referenceBack,opposite,Bool.not_false,Bool.false_eq_true,if_false,if_true,hv]
    rw [show z+(-pstep i)=z-pstep i by abel,mul_inv_cancel]
  · change (forwardReferenceLink eps (actualH n) i (gridVec n z))⁻¹*
      forwardReferenceLink eps (actualH n) i (gridVec n (z+stepVector (i,true)-pstep i))=1
    rw [show stepVector (i,true)=pstep i by rfl,add_sub_cancel_right,inv_mul_cancel]

def plaquetteWord (a b:Step):List Step:=[a,b,opposite a,opposite b]

theorem plaquetteWord_zero (a b:Step):displacement stepVector (plaquetteWord a b)=0:=by
  simp [plaquetteWord,displacement,signed_step_opposite,add_assoc,add_comm,add_left_comm]

theorem reference_plaquette_factor (n:ℕ) (eps:ℝ) (z:Alias) (a b:Step):
    referenceBackWord n eps z (plaquetteWord a b)=
      (referenceBack n eps z a*referenceBack n eps (z+stepVector a) b)*
        (referenceBack n eps z b*referenceBack n eps (z+stepVector b) a)⁻¹:=by
  have ha:referenceBack n eps (z+stepVector a+stepVector b) (opposite a)=
      (referenceBack n eps (z+stepVector b) a)⁻¹:=by
    rw [show z+stepVector a+stepVector b=z+stepVector b+stepVector a by abel]
    exact eq_inv_of_mul_eq_one_right (reference_back_cancel n eps (z+stepVector b) a)
  have hb:referenceBack n eps (z+stepVector a+stepVector b+stepVector (opposite a)) (opposite b)=
      (referenceBack n eps z b)⁻¹:=by
    rw [signed_step_opposite,show z+stepVector a+stepVector b+ -stepVector a=z+stepVector b by abel]
    exact eq_inv_of_mul_eq_one_right (reference_back_cancel n eps z b)
  simp only [plaquetteWord,referenceBackWord,mul_one,ha,hb]
  group


end
end XuGap.NativeActualPlaquetteGeometry947
#print axioms XuGap.NativeActualPlaquetteGeometry947.actualH_bounds
#print axioms XuGap.NativeActualPlaquetteGeometry947.gridVec_representative_bound
#print axioms XuGap.NativeActualPlaquetteGeometry947.signed_gridVec_shift_bound
#print axioms XuGap.NativeActualPlaquetteGeometry947.reference_back_cancel
#print axioms XuGap.NativeActualPlaquetteGeometry947.plaquetteWord_zero
#print axioms XuGap.NativeActualPlaquetteGeometry947.reference_plaquette_factor
