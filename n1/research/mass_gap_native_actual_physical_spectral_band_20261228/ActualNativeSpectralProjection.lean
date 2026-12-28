import XuGap.ActualMagneticSignMatrix
namespace XuGap.ActualNativeSpectralProjection
noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualMagneticSignMatrix
variable {I:Type*} [Fintype I] [DecidableEq I]

def spectralSign (S:Matrix I I ℂ) (hS:S.IsHermitian):Matrix I I ℂ:=
  (hS.eigenvectorUnitary:Matrix I I ℂ)*
    Matrix.diagonal (fun k=>((hS.eigenvalues k/|hS.eigenvalues k|:ℝ):ℂ))*
    star (hS.eigenvectorUnitary:Matrix I I ℂ)

theorem spectralSign_star (S:Matrix I I ℂ) (hS:S.IsHermitian):star (spectralSign S hS)=spectralSign S hS:=by
  let U:Matrix I I ℂ:=hS.eigenvectorUnitary
  let D:Matrix I I ℂ:=Matrix.diagonal (fun k=>((hS.eigenvalues k/|hS.eigenvalues k|:ℝ):ℂ))
  have hD:star D=D:=by
    ext i j
    by_cases h:i=j
    · subst j
      simp [D,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,Matrix.diagonal_apply,Complex.star_def]
    · simp [D,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,Matrix.diagonal_apply,h,Ne.symm h,Complex.star_def]
  change star (U*D*star U)=U*D*star U
  simp only [star_mul,star_star,hD,mul_assoc]

theorem spectralSign_sq (S:Matrix I I ℂ) (hS:S.IsHermitian)
    (q:ℝ) (hq:q<1) (hrow:∀ i,∑ j,‖(S*S-1) i j‖≤q):spectralSign S hS*spectralSign S hS=1:=by
  let U:Matrix I I ℂ:=hS.eigenvectorUnitary
  let D:Matrix I I ℂ:=Matrix.diagonal (fun k=>((hS.eigenvalues k/|hS.eigenvalues k|:ℝ):ℂ))
  have hU:star U*U=1:=unitary.coe_star_mul_self _
  have hU':U*star U=1:=unitary.coe_mul_star_self _
  have hD:D*D=1:=by
    unfold D
    rw [Matrix.diagonal_mul_diagonal,←Matrix.diagonal_one]
    apply congrArg Matrix.diagonal
    funext k
    have hne:hS.eigenvalues k≠0:=by
      intro hz
      have hh:=hermitian_defect_eigenvalue_bound S hS q hrow k
      rw [hz] at hh
      norm_num at hh
      linarith
    rcases lt_or_gt_of_ne hne with h|h
    · rw [abs_of_neg h]
      have he:hS.eigenvalues k/(-hS.eigenvalues k)=-1:=by field_simp
      rw [he];norm_num
    · rw [abs_of_pos h,div_self hne]
      norm_num
  change (U*D*star U)*(U*D*star U)=1
  calc
    _=U*D*(star U*U)*D*star U:=by noncomm_ring
    _=U*(D*D)*star U:=by rw [hU,mul_one,mul_assoc U D D]
    _=1:=by rw [hD,mul_one,hU']

def positiveProjection (S:Matrix I I ℂ) (hS:S.IsHermitian):Matrix I I ℂ:=
  (1/2:ℂ) • (1+spectralSign S hS)

theorem positiveProjection_star (S:Matrix I I ℂ) (hS:S.IsHermitian):
    star (positiveProjection S hS)=positiveProjection S hS:=by
  unfold positiveProjection
  rw [star_smul,star_add,star_one,spectralSign_star]
  norm_num [Complex.star_def]

theorem positiveProjection_idem (S:Matrix I I ℂ) (hS:S.IsHermitian)
    (q:ℝ) (hq:q<1) (hrow:∀ i,∑ j,‖(S*S-1) i j‖≤q):
    positiveProjection S hS*positiveProjection S hS=positiveProjection S hS:=by
  let T:=spectralSign S hS
  have ht:T*T=1:=spectralSign_sq S hS q hq hrow
  change ((1/2:ℂ) • (1+T))*((1/2:ℂ) • (1+T))=(1/2:ℂ) • (1+T)
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,add_mul,mul_add,mul_add,one_mul,one_mul,mul_one,ht]
  norm_num
  module

end
end XuGap.ActualNativeSpectralProjection
#print axioms XuGap.ActualNativeSpectralProjection.spectralSign_star
#print axioms XuGap.ActualNativeSpectralProjection.spectralSign_sq
#print axioms XuGap.ActualNativeSpectralProjection.positiveProjection_star
#print axioms XuGap.ActualNativeSpectralProjection.positiveProjection_idem
