import XuGap.NativeColorMatrixBridge947
namespace XuGap.NativeDonorColorBridge947
noncomputable section
open scoped BigOperators Matrix
open XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.NativeColorMatrixBridge947 XuGap.ActualNativeColorNorm

/-- Stationary §1 real anti-Hermitian metric −Tr(XY)/2:
the original orthonormal word coordinates are −i sigma_a.
The conventional T_a=−i sigma_a/2 differs by one global factor,
which does not change the adjoint transport. -/
def donorColorMatrix (w:Color):NativeColorMatrixBridge947.Mat:=
  (-Complex.I) • (!![w 2,w 0-Complex.I*w 1;w 0+Complex.I*w 1,-w 2]:NativeColorMatrixBridge947.Mat)

def wordToCharged (w:Color):Color:=!₂[
  (w 0-Complex.I*w 1)/(Real.sqrt 2:ℂ),
  (w 0+Complex.I*w 1)/(Real.sqrt 2:ℂ),w 2]

def chargedToWord (v:Color):Color:=!₂[
  (v 0+v 1)/(Real.sqrt 2:ℂ),
  Complex.I*(v 0-v 1)/(Real.sqrt 2:ℂ),v 2]

theorem sqrtTwo_mul:((Real.sqrt 2:ℂ)*(Real.sqrt 2:ℂ))=2:=by
  rw [←Complex.ofReal_mul,←pow_two,Real.sq_sqrt (by norm_num)]
  norm_num

theorem sqrtTwo_ne:(Real.sqrt 2:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))

theorem color_bridge_inverse (w:Color):
    chargedToWord (wordToCharged w)=w ∧ wordToCharged (chargedToWord w)=w:=by
  have hs:(Real.sqrt 2:ℂ)^2=2:=by rw [pow_two,sqrtTwo_mul]
  constructor <;> apply PiLp.ext <;> intro i <;> fin_cases i <;>
    simp [wordToCharged,chargedToWord] <;>
    field_simp [sqrtTwo_ne] <;> ring_nf <;> simp [hs,Complex.I_sq] <;> ring

theorem word_charged_matrix (w:Color):
    donorColorMatrix w=(-Complex.I*(Real.sqrt 2:ℂ)) • matOf (wordToCharged w):=by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [donorColorMatrix,matOf,wordToCharged,Matrix.smul_apply] <;>
    field_simp [sqrtTwo_ne] <;> ring

theorem wordToCharged_norm (w:Color):‖wordToCharged w‖=‖w‖:=by
  have h:‖wordToCharged w‖^2=‖w‖^2:=by
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    simp [Fin.sum_univ_three,wordToCharged,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),div_pow,Real.sq_sqrt (by norm_num:0≤(2:ℝ))]
    simp_rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
      Complex.I_re,Complex.I_im,zero_mul,one_mul,mul_zero,mul_one,sub_zero,zero_sub,add_zero,zero_add]
    ring
  nlinarith [norm_nonneg (wordToCharged w),norm_nonneg w]

theorem chargedToWord_norm (v:Color):‖chargedToWord v‖=‖v‖:=by
  rw [←wordToCharged_norm (chargedToWord v),(color_bridge_inverse v).2]

/-- Ordinary conjugation in the original real color coordinates
becomes exchange of the two charged components and conjugation of
the neutral one. This is the exact real structure carried by the
Majorana pairing, not a claim that independent charge components
are real. -/
theorem wordToCharged_conj (w:Color):
    wordToCharged (!₂[star (w 0),star (w 1),star (w 2)])=
      !₂[star (wordToCharged w 1),star (wordToCharged w 0),star (wordToCharged w 2)]:=by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [wordToCharged,star_div,star_sub,star_add,star_mul,Complex.conj_I] <;> ring

def wordToChargedLinear:Color→ₗ[ℂ]Color where
  toFun:=wordToCharged
  map_add' v w:=by apply PiLp.ext;intro i;fin_cases i <;> simp [wordToCharged,add_div,mul_add] <;> ring
  map_smul' a v:=by apply PiLp.ext;intro i;fin_cases i <;> simp [wordToCharged,smul_eq_mul,mul_div_assoc] <;> ring

def chargedToWordLinear:Color→ₗ[ℂ]Color where
  toFun:=chargedToWord
  map_add' v w:=by apply PiLp.ext;intro i;fin_cases i <;> simp [chargedToWord,add_div,mul_add] <;> ring
  map_smul' a v:=by apply PiLp.ext;intro i;fin_cases i <;> simp [chargedToWord,smul_eq_mul,mul_div_assoc] <;> ring

def wordToChargedCLM:Color→L[ℂ]Color:=wordToChargedLinear.toContinuousLinearMap
def chargedToWordCLM:Color→L[ℂ]Color:=chargedToWordLinear.toContinuousLinearMap

def donorAd (u:U):Color→L[ℂ]Color:=
  chargedToWordCLM.comp ((colorAd u).comp wordToChargedCLM)

theorem donorAd_matrix (u:U) (w:Color):
    donorColorMatrix (donorAd u w)=(u:NativeColorMatrixBridge947.Mat)*donorColorMatrix w*((u⁻¹:U):NativeColorMatrixBridge947.Mat):=by
  rw [word_charged_matrix,word_charged_matrix]
  change (-Complex.I*(Real.sqrt 2:ℂ)) • matOf (wordToCharged (chargedToWord (colorAd u (wordToCharged w))))=_
  rw [(color_bridge_inverse _).2,colorAd_embed,mul_smul_comm,smul_mul_assoc]

theorem donorAd_isometry (u:U) (hu:SU u) (w:Color):‖donorAd u w‖=‖w‖:=by
  change ‖chargedToWord (colorAd u (wordToCharged w))‖=‖w‖
  rw [chargedToWord_norm,colorAd_isometry u hu,wordToCharged_norm]

end
end XuGap.NativeDonorColorBridge947
#print axioms XuGap.NativeDonorColorBridge947.sqrtTwo_mul
#print axioms XuGap.NativeDonorColorBridge947.sqrtTwo_ne
#print axioms XuGap.NativeDonorColorBridge947.color_bridge_inverse
#print axioms XuGap.NativeDonorColorBridge947.word_charged_matrix
#print axioms XuGap.NativeDonorColorBridge947.wordToCharged_norm
#print axioms XuGap.NativeDonorColorBridge947.chargedToWord_norm
#print axioms XuGap.NativeDonorColorBridge947.wordToCharged_conj
#print axioms XuGap.NativeDonorColorBridge947.donorAd_matrix
#print axioms XuGap.NativeDonorColorBridge947.donorAd_isometry
