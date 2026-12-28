import XuGap.NativeMagneticSampleOperator947
import XuGap.NativePhysicalColorTensor947
import XuGap.NativeDonorColorBridge947
import XuGap.ActualMagneticAdjointChord
namespace XuGap.NativeDonorAdjointChord947
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
open XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.NativeColorMatrixBridge947 XuGap.ActualNativeColorNorm
open XuGap.NativeMagneticSampleOperator947 XuGap.ActualMagneticAdjointChord
open XuGap.NativePhysicalColorTensor947 XuGap.NativeDonorColorBridge947
theorem entry_le_opNorm (M:NativeColorMatrixBridge947.Mat) (i j:Fin 2):‖M i j‖≤‖M‖:=by
  rw [Matrix.cstar_norm_def]
  let v:EuclideanSpace ℂ (Fin 2):=EuclideanSpace.single j 1
  have hv:‖v‖=1:=by simp [v,EuclideanSpace.norm_single]
  have he:Matrix.toEuclideanCLM (n:=Fin 2) (𝕜:=ℂ) M v i=M i j:=by
    have h:=congrArg (fun a:Fin 2→ℂ=>a i) (Matrix.piLp_equiv_toEuclideanCLM M v)
    change Matrix.toEuclideanCLM (n:=Fin 2) (𝕜:=ℂ) M v i=(∑ l:Fin 2,M i l*v l) at h
    rw [h]
    simp [v,EuclideanSpace.single_apply]
  rw [←he]
  exact (PiLp.norm_apply_le _ _).trans (((Matrix.toEuclideanCLM (n:=Fin 2) (𝕜:=ℂ) M).le_opNorm v).trans_eq (by rw [hv,mul_one]))

theorem matOf_opNorm (v:Color):‖matOf v‖≤4*‖v‖:=by
  apply entry_opNorm _ _ (norm_nonneg _)
  intro i j
  have h1:‖matOf v i j‖^2≤∑ k:Fin 2,‖matOf v i k‖^2:=
    Finset.single_le_sum (fun k:Fin 2=>fun _=>sq_nonneg ‖matOf v i k‖) (Finset.mem_univ j)
  have h2:(∑ k:Fin 2,‖matOf v i k‖^2)≤frob2 (matOf v):=
    Finset.single_le_sum (fun l:Fin 2=>fun _=>Finset.sum_nonneg (fun k:Fin 2=>fun _=>sq_nonneg ‖matOf v l k‖)) (Finset.mem_univ i)
  exact le_of_sq_le_sq ((h1.trans h2).trans_eq (matOf_frob2 v)) (norm_nonneg _)

theorem vecOf_opNorm (M:NativeColorMatrixBridge947.Mat):‖vecOf M‖≤2*‖M‖:=by
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_three,vecOf,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,Real.sq_sqrt (by norm_num:0≤(2:ℝ))]
  have h0:=pow_le_pow_left₀ (norm_nonneg _) (entry_le_opNorm M 0 1) 2
  have h1:=pow_le_pow_left₀ (norm_nonneg _) (entry_le_opNorm M 1 0) 2
  have h2:=pow_le_pow_left₀ (norm_nonneg _) (entry_le_opNorm M 0 0) 2
  nlinarith


theorem colorAd_chord (u:U) (hu:SU u):‖colorAd u-1‖≤16*‖(u:NativeColorMatrixBridge947.Mat)-1‖:=by
  have hv:‖((u⁻¹:U):NativeColorMatrixBridge947.Mat)‖≤1:=(unitary_opNorm _ (SU_inv hu).1).le
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖vecOf ((u:NativeColorMatrixBridge947.Mat)*matOf v*((u⁻¹:U):NativeColorMatrixBridge947.Mat))-v‖≤_
  have he:vecOf ((u:NativeColorMatrixBridge947.Mat)*matOf v*((u⁻¹:U):NativeColorMatrixBridge947.Mat))-vecOf (matOf v)=
      vecOf ((u:NativeColorMatrixBridge947.Mat)*matOf v*((u⁻¹:U):NativeColorMatrixBridge947.Mat)-matOf v):=by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [vecOf,mul_sub]
  have hvv:vecOf ((u:NativeColorMatrixBridge947.Mat)*matOf v*((u⁻¹:U):NativeColorMatrixBridge947.Mat))-v=
      vecOf ((u:NativeColorMatrixBridge947.Mat)*matOf v*((u⁻¹:U):NativeColorMatrixBridge947.Mat))-vecOf (matOf v):=by rw [vecOf_matOf]
  rw [hvv,he]
  have h:=adjoint_chord (u:NativeColorMatrixBridge947.Mat) ((u⁻¹:U):NativeColorMatrixBridge947.Mat) (matOf v) hv u.inv_val
  calc
    _≤2*‖(u:NativeColorMatrixBridge947.Mat)*matOf v*((u⁻¹:U):NativeColorMatrixBridge947.Mat)-matOf v‖:=vecOf_opNorm _
    _≤2*(2*‖(u:NativeColorMatrixBridge947.Mat)-1‖*‖matOf v‖):=mul_le_mul_of_nonneg_left h (by norm_num)
    _≤2*(2*‖(u:NativeColorMatrixBridge947.Mat)-1‖*(4*‖v‖)):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (matOf_opNorm v) (by positivity)) (by norm_num)
    _=_:=by ring

theorem donorAd_chord (u:U) (hu:SU u):‖donorAd u-1‖≤16*‖(u:NativeColorMatrixBridge947.Mat)-1‖:=by
  have hc:=colorAd_chord u hu
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  change ‖chargedToWord (colorAd u (wordToCharged w))-w‖≤_
  have hw:chargedToWord (colorAd u (wordToCharged w))-w=
      chargedToWord (colorAd u (wordToCharged w))-chargedToWord (wordToCharged w):=by rw [(color_bridge_inverse w).1]
  rw [hw]
  -- use the same original word-to-charged isometry, not another field
  have he:chargedToWord (colorAd u (wordToCharged w))-chargedToWord (wordToCharged w)=
      chargedToWord (colorAd u (wordToCharged w)-wordToCharged w):=by
    exact (chargedToWordCLM.map_sub _ _).symm
  rw [he,chargedToWord_norm]
  have hh:‖(colorAd u-1) (wordToCharged w)‖≤‖colorAd u-1‖*‖wordToCharged w‖:=(colorAd u-1).le_opNorm _
  rw [wordToCharged_norm] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))

end
end XuGap.NativeDonorAdjointChord947
#print axioms XuGap.NativeDonorAdjointChord947.entry_le_opNorm
#print axioms XuGap.NativeDonorAdjointChord947.matOf_opNorm
#print axioms XuGap.NativeDonorAdjointChord947.vecOf_opNorm
#print axioms XuGap.NativeDonorAdjointChord947.colorAd_chord
#print axioms XuGap.NativeDonorAdjointChord947.donorAd_chord
