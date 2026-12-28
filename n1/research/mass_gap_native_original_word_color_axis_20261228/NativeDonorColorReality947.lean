import XuGap.NativeDonorColorBridge947
namespace XuGap.NativeDonorColorReality947
noncomputable section
open scoped BigOperators Matrix Matrix.L2OpNorm
open XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.NativeColorMatrixBridge947 XuGap.NativeDonorColorBridge947
open XuGap.ActualNativeColorNorm

def colorConj (w:Color):Color:=!₂[star (w 0),star (w 1),star (w 2)]

theorem donorColorMatrix_injective:Function.Injective donorColorMatrix:=by
  intro v w h
  rw [word_charged_matrix,word_charged_matrix] at h
  let c:ℂ:=-Complex.I*(Real.sqrt 2:ℂ)
  have hc:c≠0:=mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) sqrtTwo_ne
  have hh:=congrArg (fun M:NativeColorMatrixBridge947.Mat=>c⁻¹ • M) h
  change c⁻¹ • (c • matOf (wordToCharged v))=c⁻¹ • (c • matOf (wordToCharged w)) at hh
  rw [smul_smul,smul_smul,inv_mul_cancel₀ hc,one_smul,one_smul] at hh
  have h2:=congrArg vecOf hh
  rw [vecOf_matOf,vecOf_matOf] at h2
  have h3:=congrArg chargedToWord h2
  rwa [(color_bridge_inverse v).1,(color_bridge_inverse w).1] at h3

theorem donorColorMatrix_conj (w:Color):donorColorMatrix (colorConj w)= -(donorColorMatrix w)ᴴ:=by
  ext i j
  fin_cases i <;> fin_cases j
  · change -Complex.I*star (w 2)= -star (-Complex.I*w 2)
    simp [star_mul,Complex.conj_I,mul_comm]
  · change -Complex.I*(star (w 0)-Complex.I*star (w 1))=
      -star (-Complex.I*(w 0+Complex.I*w 1))
    simp [star_mul,star_add,Complex.conj_I]
    ring
  · change -Complex.I*(star (w 0)+Complex.I*star (w 1))=
      -star (-Complex.I*(w 0-Complex.I*w 1))
    simp [star_mul,star_sub,Complex.conj_I]
    ring
  · change -Complex.I*(-star (w 2))= -star (-Complex.I*(-w 2))
    simp [star_mul,Complex.conj_I,mul_comm]

/-- Actual SU2 adjoint commutes ordinary conjugation in the literal
original real color basis, obtained from the anti-Hermitian matrix
involution, not assumed as an abstract real coefficient. -/
theorem donorAd_colorConj (u:U) (hu:SU u) (w:Color):
    donorAd u (colorConj w)=colorConj (donorAd u w):=by
  apply donorColorMatrix_injective
  have hstar:((u⁻¹:U):NativeColorMatrixBridge947.Mat)ᴴ=(u:NativeColorMatrixBridge947.Mat):=by
    rw [unitary_inv_star u hu,Matrix.conjTranspose_conjTranspose]
  calc
    _=(u:NativeColorMatrixBridge947.Mat)*(-(donorColorMatrix w)ᴴ)*((u⁻¹:U):NativeColorMatrixBridge947.Mat):=by
      rw [donorAd_matrix,donorColorMatrix_conj]
    _= -((u:NativeColorMatrixBridge947.Mat)*donorColorMatrix w*((u⁻¹:U):NativeColorMatrixBridge947.Mat))ᴴ:=by
      rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hstar,←unitary_inv_star u hu]
      noncomm_ring
    _=_:=by rw [←donorAd_matrix,←donorColorMatrix_conj]

theorem donorAd_mul (u v:U):donorAd (u*v)=donorAd u*donorAd v:=by
  apply ContinuousLinearMap.ext
  intro w
  apply donorColorMatrix_injective
  change donorColorMatrix (donorAd (u*v) w)=donorColorMatrix (donorAd u (donorAd v w))
  rw [donorAd_matrix,donorAd_matrix,donorAd_matrix,mul_inv_rev]
  change ((u:NativeColorMatrixBridge947.Mat)*(v:NativeColorMatrixBridge947.Mat))*donorColorMatrix w*
    (((v⁻¹:U):NativeColorMatrixBridge947.Mat)*((u⁻¹:U):NativeColorMatrixBridge947.Mat))=_
  noncomm_ring

def donorBasis (j:Fin 3):Color:=EuclideanSpace.single j 1

theorem donorBasis_conj (j:Fin 3):colorConj (donorBasis j)=donorBasis j:=by
  apply PiLp.ext
  intro i
  fin_cases i <;> fin_cases j <;> simp [colorConj,donorBasis,EuclideanSpace.single_apply]

theorem colorConj_entry (w:Color) (i:Fin 3):colorConj w i=star (w i):=by
  fin_cases i <;> rfl

/-- Literal donor real-coordinate entry of the actual SU2 adjoint,
computed on the exact orthonormal word basis; no abstract matrix
inverse or arbitrary real matrix assumption. -/
theorem donorAd_entry_real (u:U) (hu:SU u) (i j:Fin 3):
    star (donorAd u (donorBasis j) i)=donorAd u (donorBasis j) i:=by
  have h:=donorAd_colorConj u hu (donorBasis j)
  rw [donorBasis_conj] at h
  have hh:=congrArg (fun v:Color=>v i) h
  change donorAd u (donorBasis j) i=colorConj (donorAd u (donorBasis j)) i at hh
  rw [colorConj_entry] at hh
  exact hh.symm

end
end XuGap.NativeDonorColorReality947
#print axioms XuGap.NativeDonorColorReality947.donorColorMatrix_injective
#print axioms XuGap.NativeDonorColorReality947.donorColorMatrix_conj
#print axioms XuGap.NativeDonorColorReality947.donorAd_colorConj
#print axioms XuGap.NativeDonorColorReality947.donorAd_mul
#print axioms XuGap.NativeDonorColorReality947.donorBasis_conj
#print axioms XuGap.NativeDonorColorReality947.colorConj_entry
#print axioms XuGap.NativeDonorColorReality947.donorAd_entry_real
