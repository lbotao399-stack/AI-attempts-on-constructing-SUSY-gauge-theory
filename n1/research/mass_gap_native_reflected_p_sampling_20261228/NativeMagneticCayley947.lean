import XuGap.NativeMagneticPerturbCovariance947
import XuGap.NativePSU2947
namespace XuGap.NativeMagneticCayley947
noncomputable section
open scoped Matrix
open Complex
open XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.NativeMagneticPerturbCovariance947
open XuGap.NativeMagneticNeutralLift947 (perturbColor)

def cayleyDen (t:ℝ) (z:ℂ):ℝ:=1+t^2*Complex.normSq z
def cayleyDiag (t:ℝ) (z:ℂ):ℝ:=(1-t^2*Complex.normSq z)/cayleyDen t z
def cayleyOff (t:ℝ) (z:ℂ):ℂ:=(-2*Complex.I*(t:ℂ)*z)/(cayleyDen t z:ℂ)

def cayleyMat (t:ℝ) (z:ℂ):Mat :=
  !![(cayleyDiag t z:ℂ),cayleyOff t z; -star (cayleyOff t z),(cayleyDiag t z:ℂ)]

theorem cayleyDen_pos (t:ℝ) (z:ℂ):0<cayleyDen t z:=by
  unfold cayleyDen
  nlinarith [mul_nonneg (sq_nonneg t) (Complex.normSq_nonneg z)]

theorem cayley_sphere (t:ℝ) (z:ℂ):
    (cayleyDiag t z)^2+Complex.normSq (cayleyOff t z)=1:=by
  have h:=cayleyDen_pos t z
  have hc:(cayleyDen t z:ℂ)≠0:=Complex.ofReal_ne_zero.mpr h.ne'
  unfold cayleyDiag cayleyOff
  rw [Complex.normSq_div,Complex.normSq_mul,Complex.normSq_mul,Complex.normSq_mul]
  simp [Complex.normSq_I,Complex.normSq_ofReal]
  unfold cayleyDen at *
  field_simp
  ring

theorem cayleyMat_unitary (t:ℝ) (z:ℂ):(cayleyMat t z)ᴴ*cayleyMat t z=1:=by
  have hs:=cayley_sphere t z
  have hsc:((cayleyDiag t z)^2:ℂ)+(Complex.normSq (cayleyOff t z):ℂ)=1:=by exact_mod_cast hs
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cayleyMat,Matrix.mul_apply,Fin.sum_univ_two,Complex.star_def,Complex.conj_ofReal,Matrix.one_apply]
  · rw [Complex.mul_conj]
    simpa [pow_two,add_comm] using hsc
  · ring
  · ring
  · rw [←Complex.normSq_eq_conj_mul_self]
    simpa [pow_two,add_comm] using hsc

theorem cayleyMat_det (t:ℝ) (z:ℂ):Matrix.det (cayleyMat t z)=1:=by
  have hs:=cayley_sphere t z
  have hsc:((cayleyDiag t z)^2:ℂ)+(Complex.normSq (cayleyOff t z):ℂ)=1:=by exact_mod_cast hs
  rw [Matrix.det_fin_two]
  simp [cayleyMat,sub_eq_add_neg,mul_neg,Complex.star_def,Complex.mul_conj]
  simpa [pow_two] using hsc

theorem cayleyMat_unitary_right (t:ℝ) (z:ℂ):cayleyMat t z*(cayleyMat t z)ᴴ=1:=by
  exact Matrix.mul_eq_one_comm.mp (cayleyMat_unitary t z)

def cayleyU (t:ℝ) (z:ℂ):U :=
  ⟨cayleyMat t z,(cayleyMat t z)ᴴ,cayleyMat_unitary_right t z,cayleyMat_unitary t z⟩

theorem cayleyU_SU (t:ℝ) (z:ℂ):SU (cayleyU t z):=
  ⟨cayleyMat_unitary t z,cayleyMat_det t z⟩

theorem cayley_rotate (t a:ℝ) (z:ℂ):
    diagonalRotation a*cayleyMat t z*diagonalRotation (-a)=
      cayleyMat t (Complex.exp (2*Complex.I*(a:ℂ))*z):=by
  have hnorm:Complex.normSq (Complex.exp (2*Complex.I*(a:ℂ))*z)=Complex.normSq z:=by
    rw [Complex.normSq_mul,Complex.normSq_eq_norm_sq,Complex.norm_exp]
    simp [Complex.mul_re]
  have hd:cayleyDen t (Complex.exp (2*Complex.I*(a:ℂ))*z)=cayleyDen t z:=by simp [cayleyDen,hnorm]
  have hdec (w:ℂ):cayleyMat t w=(cayleyDiag t w:ℂ) • (1:Mat)+
      ((-2*Complex.I*(t:ℂ))/(cayleyDen t w:ℂ)) • perturbColor w:=by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cayleyMat,cayleyOff,perturbColor,Matrix.one_apply,Complex.star_def,Complex.conj_ofReal,div_eq_mul_inv] <;> ring_nf
  rw [hdec,hdec]
  have hdiag:cayleyDiag t (Complex.exp (2*Complex.I*(a:ℂ))*z)=cayleyDiag t z:=by simp [cayleyDiag,hnorm,hd]
  rw [hdiag,hd,Matrix.mul_add,Matrix.add_mul]
  simp_rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,perturbColor_rotate]
  rw [←diagonalRotation_add,add_neg_cancel,diagonalRotation_zero]
end
end XuGap.NativeMagneticCayley947
#print axioms XuGap.NativeMagneticCayley947.cayleyDen_pos
#print axioms XuGap.NativeMagneticCayley947.cayley_sphere
#print axioms XuGap.NativeMagneticCayley947.cayleyMat_unitary
#print axioms XuGap.NativeMagneticCayley947.cayleyMat_det
#print axioms XuGap.NativeMagneticCayley947.cayleyMat_unitary_right
#print axioms XuGap.NativeMagneticCayley947.cayleyU_SU
#print axioms XuGap.NativeMagneticCayley947.cayley_rotate
