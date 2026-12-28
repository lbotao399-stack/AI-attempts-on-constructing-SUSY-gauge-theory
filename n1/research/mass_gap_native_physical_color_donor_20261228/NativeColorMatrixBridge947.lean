import XuGap.ActualNativeColorNorm
import XuGap.NativePSU2947
import XuGap.NativeMagneticNeutralLift947
namespace XuGap.NativeColorMatrixBridge947
noncomputable section
open scoped BigOperators Matrix InnerProductSpace
open XuGap.ActualNativeColorNorm
open XuGap.NativePTransitions947 XuGap.NativePSU2947

abbrev Mat:=NativePTransitions947.Mat

def matOf (v:Color):Mat:=!![v 2/(Real.sqrt 2:ℂ),v 0;v 1,-v 2/(Real.sqrt 2:ℂ)]
def vecOf (M:Mat):Color:=!₂[M 0 1,M 1 0,(Real.sqrt 2:ℂ)*M 0 0]

theorem matOf_trace (v:Color):Matrix.trace (matOf v)=0:=by
  simp [Matrix.trace,matOf,Fin.sum_univ_two,neg_div]

theorem vecOf_matOf (v:Color):vecOf (matOf v)=v:=by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [vecOf,matOf,Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num:0<(2:ℝ)))]
  all_goals field_simp

theorem matOf_vecOf (M:Mat) (hM:Matrix.trace M=0):matOf (vecOf M)=M:=by
  have hd:M 1 1= -M 0 0:=by
    simp only [Matrix.trace,Fin.sum_univ_two] at hM
    change M 0 0+M 1 1=0 at hM
    linear_combination hM
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matOf,vecOf,hd,Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num:0<(2:ℝ)))]
  all_goals field_simp
  all_goals ring_nf

theorem matOf_add (v w:Color):matOf (v+w)=matOf v+matOf w:=by
  ext i j;fin_cases i <;> fin_cases j <;> simp [matOf,add_div,neg_add,add_comm]

theorem matOf_smul (c:ℂ) (v:Color):matOf (c • v)=c • matOf v:=by
  ext i j;fin_cases i <;> fin_cases j <;> simp [matOf,Matrix.smul_apply,mul_div_assoc,neg_div,mul_neg,neg_mul]

theorem vecOf_add (M N:Mat):vecOf (M+N)=vecOf M+vecOf N:=by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [vecOf,mul_add]

theorem vecOf_smul (c:ℂ) (M:Mat):vecOf (c • M)=c • vecOf M:=by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [vecOf,Matrix.smul_apply,mul_assoc,mul_left_comm,mul_comm]

def frob2 (M:Mat):ℝ:=∑ i:Fin 2,∑ j:Fin 2,‖M i j‖^2

theorem matOf_frob2 (v:Color):frob2 (matOf v)=‖v‖^2:=by
  have hs:(Real.sqrt 2)^2=2:=Real.sq_sqrt (by norm_num)
  rw [PiLp.norm_sq_eq_of_L2]
  simp [frob2,Fin.sum_univ_two,Fin.sum_univ_three,matOf,norm_div,norm_neg,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),div_pow,hs]
  ring_nf

theorem trace_frob2 (M:Mat):Matrix.trace (Mᴴ*M)=(frob2 M:ℂ):=by
  unfold Matrix.trace frob2
  push_cast
  simp only [Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.star_def,←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]

theorem trace_conjugate (u:U) (M:Mat):
    Matrix.trace ((u:Mat)*M*((u⁻¹:U):Mat))=Matrix.trace M:=by
  have hi:((u⁻¹:U):Mat)*(u:Mat)=1:=u.inv_val
  rw [Matrix.mul_assoc,Matrix.trace_mul_comm (u:Mat),Matrix.mul_assoc,hi,Matrix.mul_one]

theorem unitary_inv_star (u:U) (hu:SU u):((u⁻¹:U):Mat)=(u:Mat)ᴴ:=by
  calc
    _=(((u:Mat)ᴴ*(u:Mat))*((u⁻¹:U):Mat)):=by rw [hu.1,one_mul]
    _=_:=by
      have hi:(u:Mat)*((u⁻¹:U):Mat)=1:=u.val_inv
      rw [mul_assoc,hi,mul_one]

theorem frob2_conjugate (u:U) (hu:SU u) (M:Mat):
    frob2 ((u:Mat)*M*((u⁻¹:U):Mat))=frob2 M:=by
  apply Complex.ofReal_injective
  rw [←trace_frob2,←trace_frob2]
  have hstar:=unitary_inv_star u hu
  rw [hstar]
  have he:(((u:Mat)*M*(u:Mat)ᴴ)ᴴ*((u:Mat)*M*(u:Mat)ᴴ))=
      (u:Mat)*(Mᴴ*M)*(u:Mat)ᴴ:=by
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    calc
      _=(u:Mat)*(Mᴴ*((u:Mat)ᴴ*(u:Mat))*M)*(u:Mat)ᴴ:=by noncomm_ring
      _=_:=by rw [hu.1,Matrix.mul_one]
  rw [he,←hstar,trace_conjugate]

/-- Literal complex orthonormal color coordinates of the actual
fundamental adjoint represented on traceless 2x2 matrices. E+, E−,
sigma3/sqrt2 have exactly the Frobenius metric (neutral weight2
in unnormalized sigma3 component). -/
def colorAdLinear (u:U):Color→ₗ[ℂ]Color where
  toFun v:=vecOf ((u:Mat)*matOf v*((u⁻¹:U):Mat))
  map_add' v w:=by rw [matOf_add,mul_add,add_mul,vecOf_add]
  map_smul' c v:=by rw [matOf_smul,mul_smul_comm,smul_mul_assoc,vecOf_smul];rfl

def colorAd (u:U):Color→L[ℂ]Color:=(colorAdLinear u).toContinuousLinearMap

theorem colorAd_embed (u:U) (v:Color):
    matOf (colorAd u v)=(u:Mat)*matOf v*((u⁻¹:U):Mat):=by
  apply matOf_vecOf
  rw [trace_conjugate,matOf_trace]

theorem colorAd_isometry (u:U) (hu:SU u) (v:Color):
    ‖colorAd u v‖=‖v‖:=by
  have h:‖colorAd u v‖^2=‖v‖^2:=by
    rw [←matOf_frob2, colorAd_embed,frob2_conjugate u hu,matOf_frob2]
  nlinarith [norm_nonneg (colorAd u v),norm_nonneg v]

theorem colorAd_norm_le (u:U) (hu:SU u):‖colorAd u‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  rw [colorAd_isometry u hu,one_mul]

theorem colorAd_mul (u v:U):colorAd (u*v)=colorAd u*colorAd v:=by
  apply ContinuousLinearMap.ext
  intro w
  change vecOf (((u*v:U):Mat)*matOf w*((((u*v:U)⁻¹):U):Mat))=
    vecOf ((u:Mat)*matOf (colorAd v w)*((u⁻¹:U):Mat))
  rw [colorAd_embed,mul_inv_rev]
  change vecOf (((u:Mat)*(v:Mat))*matOf w*(((v⁻¹:U):Mat)*((u⁻¹:U):Mat)))=_
  noncomm_ring

end
end XuGap.NativeColorMatrixBridge947
#print axioms XuGap.NativeColorMatrixBridge947.matOf_trace
#print axioms XuGap.NativeColorMatrixBridge947.vecOf_matOf
#print axioms XuGap.NativeColorMatrixBridge947.matOf_vecOf
#print axioms XuGap.NativeColorMatrixBridge947.matOf_add
#print axioms XuGap.NativeColorMatrixBridge947.matOf_smul
#print axioms XuGap.NativeColorMatrixBridge947.vecOf_add
#print axioms XuGap.NativeColorMatrixBridge947.vecOf_smul
#print axioms XuGap.NativeColorMatrixBridge947.matOf_frob2
#print axioms XuGap.NativeColorMatrixBridge947.trace_frob2
#print axioms XuGap.NativeColorMatrixBridge947.trace_conjugate
#print axioms XuGap.NativeColorMatrixBridge947.unitary_inv_star
#print axioms XuGap.NativeColorMatrixBridge947.frob2_conjugate
#print axioms XuGap.NativeColorMatrixBridge947.colorAd_embed
#print axioms XuGap.NativeColorMatrixBridge947.colorAd_isometry
#print axioms XuGap.NativeColorMatrixBridge947.colorAd_norm_le
#print axioms XuGap.NativeColorMatrixBridge947.colorAd_mul
