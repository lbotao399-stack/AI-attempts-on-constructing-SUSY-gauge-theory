import ActualHemisphereDensity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! Actual Pauli Lie coordinate normalization. For H=x·sigma, exact
traceless Hermitian algebra, norm r=|x|, and fundamental exp
cos(r) I + I*sinc(r) H, including the origin. -/
namespace Step17Source.Occupied.HardTwo
open scoped B1PaperLite
noncomputable section
open Classical Matrix Complex Real NormedSpace MeasureTheory
open scoped Matrix BigOperators Matrix.Norms.L2Operator Real
attribute [local instance] YM.CF.opCStarAlgebra
set_option maxHeartbeats 1000000

def pauliMat (b : P3) : Mat2 :=
  !![(b 2:ℂ),(b 0:ℂ)-Complex.I*(b 1:ℂ);
    (b 0:ℂ)+Complex.I*(b 1:ℂ),-(b 2:ℂ)]

def pauliRead (A : Mat2) : P3 := ![(A 0 1).re,-(A 0 1).im,(A 0 0).re]

def pauliRadius (b : P3) : ℝ := Real.sqrt (bSq b)

theorem pauliMat_hermitian (b : P3) : (pauliMat b).IsHermitian := by
  change star (pauliMat b)=pauliMat b
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [pauliMat,Matrix.star_apply,Complex.add_re,Complex.add_im,Complex.sub_re,
      Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im]

theorem pauliMat_trace (b : P3) : Matrix.trace (pauliMat b)=0 := by simp [pauliMat,Matrix.trace_fin_two]

theorem pauliMat_owner_basis (b : P3) :
    pauliMat b=∑ j : Fin 3,(b j:ℂ) • B1PaperLite.pauli j := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliMat,B1PaperLite.pauli,Paper.actualPortTargetPauli432,Fin.sum_univ_three] <;> ring

theorem pauliRead_mat (b : P3) : pauliRead (pauliMat b)=b := by
  funext j
  fin_cases j <;> simp [pauliRead,pauliMat,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im]

theorem pauliMat_read {A : Mat2} (hA : A.IsHermitian) (htr : Matrix.trace A=0) :
    pauliMat (pauliRead A)=A := by
  have hs : star A=A := hA
  have e0 := congrArg (fun M : Mat2=>M 0 0) hs
  have e1 := congrArg (fun M : Mat2=>M 1 0) hs
  have h00 : (A 0 0).im=0 := by
    have e := congrArg Complex.im e0
    simp [Matrix.star_apply] at e
    linarith
  have h10 : A 1 0=star (A 0 1) := by simpa [Matrix.star_apply] using e1.symm
  have h11 : A 1 1= - A 0 0 := by
    rw [Matrix.trace_fin_two] at htr
    linear_combination htr
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [pauliMat,pauliRead,h00,h10,h11,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im]

theorem bSq_nonneg (b : P3) : 0≤bSq b := by unfold bSq; positivity

theorem pauliRadius_sq (b : P3) : pauliRadius b^2=bSq b := Real.sq_sqrt (bSq_nonneg b)

theorem pauliRadius_nonneg (b : P3) : 0≤pauliRadius b := Real.sqrt_nonneg _

theorem pauliMat_square (b : P3) :
    pauliMat b*pauliMat b=(bSq b:ℂ) • (1:Mat2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [pauliMat,bSq,pow_two,Matrix.mul_apply,Fin.sum_univ_two,
      Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im] <;> ring

theorem pauliMat_norm (b : P3) : ‖pauliMat b‖=pauliRadius b := by
  have h := CStarRing.norm_star_mul_self (x:=pauliMat b)
  rw [(pauliMat_hermitian b).star_eq,pauliMat_square,norm_smul,norm_one,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (bSq_nonneg b)] at h
  apply (sq_eq_sq₀ (norm_nonneg _) (pauliRadius_nonneg b)).mp
  rw [pow_two,pauliRadius_sq,←h]

/-- True su(2) Pauli exponential with the continuous sinc at zero.
Hermitian spectral diagonalization proves the identity without using
a general unsupported matrix exponential determinant result. -/
theorem pauliMat_exp (b : P3) :
    NormedSpace.exp (Complex.I • pauliMat b)=
      (Real.cos (pauliRadius b):ℂ) • (1:Mat2)+
      (Complex.I*(Real.sinc (pauliRadius b):ℂ)) • pauliMat b := by
  letI : NormedAlgebra ℚ Mat2 := NormedAlgebra.restrictScalars ℚ ℂ Mat2
  let r := pauliRadius b
  let A := pauliMat b
  by_cases hr:r=0
  · have hz : A=0 := norm_eq_zero.mp (by exact (pauliMat_norm b).trans hr)
    change NormedSpace.exp (Complex.I • A)=_
    change _=(Real.cos r:ℂ) • (1:Mat2)+(Complex.I*(Real.sinc r:ℂ)) • A
    rw [hz,hr]
    simp
  let H : A.IsHermitian := pauliMat_hermitian b
  let Q := H.eigenvectorUnitary
  let D : Mat2 := Matrix.diagonal (fun i=>(H.eigenvalues i:ℂ))
  let f := Unitary.conjStarAlgAut ℂ Mat2 Q
  have hf : A=f D := H.spectral_theorem
  have hc : Continuous f := by
    change Continuous (fun M : Mat2=>Q.val*M*(star Q : unitary Mat2).val)
    exact (continuous_const.mul continuous_id).mul continuous_const
  have hsq : A*A=(r^2:ℂ) • (1:Mat2) := by
    change pauliMat b*pauliMat b=((pauliRadius b)^2:ℂ) • (1:Mat2)
    rw [pauliMat_square,←Complex.ofReal_pow,pauliRadius_sq]
  have hd : D*D=(r^2:ℂ) • (1:Mat2) := by
    apply f.injective
    rw [map_mul]
    change f D * f D=f _
    rw [←hf,hsq]
    simp
  have hangle (i : Fin 2) : H.eigenvalues i=r ∨ H.eigenvalues i=-r := by
    have he := congrArg (fun M : Mat2=>M i i) hd
    rw [show D=Matrix.diagonal (fun j=>(H.eigenvalues j:ℂ)) from rfl,
      Matrix.diagonal_mul_diagonal,Matrix.diagonal_apply_eq] at he
    have he' : (H.eigenvalues i)^2=r^2 := by
      have hh : (H.eigenvalues i:ℂ)*(H.eigenvalues i:ℂ)=((r*r:ℝ):ℂ) := by
        simpa [pow_two] using he
      rw [pow_two,pow_two]
      exact_mod_cast hh
    exact sq_eq_sq_iff_eq_or_eq_neg.mp he'
  have hdiag : Complex.I • D=Matrix.diagonal (fun i=>Complex.I*(H.eigenvalues i:ℂ)) := by
    unfold D; rw [←Matrix.diagonal_smul]; rfl
  have hrc : (r:ℂ)≠0 := by exact_mod_cast hr
  have hscalar (i : Fin 2) :
      Complex.exp (Complex.I*(H.eigenvalues i:ℂ)) =
        (Real.cos r:ℂ)+Complex.I*(Real.sinc r:ℂ)*(H.eigenvalues i:ℂ) := by
    rcases hangle i with he|he
    · rw [he,mul_comm Complex.I,Complex.exp_mul_I,Real.sinc_of_ne_zero hr]
      push_cast
      field_simp [hrc]
    · rw [he,mul_comm Complex.I,Complex.exp_mul_I,Real.sinc_of_ne_zero hr]
      simp [Complex.cos_neg,Complex.sin_neg]
      field_simp [hrc]
  have hDexp : NormedSpace.exp (Complex.I • D)=
      (Real.cos r:ℂ) • (1:Mat2)+(Complex.I*(Real.sinc r:ℂ)) • D := by
    rw [hdiag,exp_diag_two]
    unfold D
    ext i j
    by_cases hij : i=j
    · subst j; simp [hscalar]
    · simp [Matrix.diagonal_apply_ne _ hij,Matrix.one_apply_ne hij]
  change NormedSpace.exp (Complex.I • A)=
    (Real.cos r:ℂ) • (1:Mat2)+(Complex.I*(Real.sinc r:ℂ)) • A
  have he : Complex.I • A=f (Complex.I • D) := by rw [hf,map_smul]
  rw [he,←NormedSpace.map_exp f hc,hDexp,map_add,map_smul,map_one,map_smul,←hf]

theorem pauliMat_exp_qMatrix (b : P3) :
    NormedSpace.exp (Complex.I • pauliMat b)=qMatrix (WithLp.toLp 2
      ![Real.cos (pauliRadius b),Real.sinc (pauliRadius b)*b 0,
        Real.sinc (pauliRadius b)*b 1,Real.sinc (pauliRadius b)*b 2]) := by
  rw [pauliMat_exp]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [qMatrix,pauliMat,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im]

end
end Step17Source.Occupied.HardTwo

#print axioms Step17Source.Occupied.HardTwo.pauliMat_exp_qMatrix
