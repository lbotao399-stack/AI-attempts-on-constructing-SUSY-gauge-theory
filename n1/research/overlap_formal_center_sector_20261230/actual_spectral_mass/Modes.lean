import Coefficients
import YM.CF.Fock.PfMinor

/-! Multiplicities from the original charge and chirality. A reflection inside
one eigenvalue block preserves the oriented nondegenerate skew form. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM.CF YM.CF.Fock Actual1655.Transport
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.Spectral

variable {I : Type} [LinearOrder I] [Fintype I]

theorem pf_det (A : Op I) (sk : Aᵀ = -A) : (pf A Finset.univ)^2 = A.det := by
  rw [pf_square _ _ sk,volume]

theorem pf_cov (P A : Op I) :
    pf (P * A * Pᵀ) Finset.univ = P.det * pf A Finset.univ :=
  top false P A []

omit [Fintype I] in
theorem star_diag (z : I → ℂ) :
    star (Matrix.diagonal z) = Matrix.diagonal (fun i => star (z i)) := by
  ext i j
  by_cases h : i = j
  · subst j; simp [Matrix.star_apply]
  · simp [Matrix.star_apply,h,Ne.symm h]

theorem mode_action (D : Op I) (V : UNI I) (z : I → ℂ)
    (diag : D = V.val * Matrix.diagonal z * star V.val) :
    D * V.val = V.val * Matrix.diagonal z := by
  rw [diag,mul_assoc,V.property.1,mul_one]

theorem star_action (D : Op I) (V : UNI I) (z : I → ℂ)
    (diag : D = V.val * Matrix.diagonal z * star V.val) :
    star D * V.val = V.val * Matrix.diagonal (fun i => star (z i)) := by
  apply mode_action
  rw [diag,star_mul,star_star,star_mul,star_diag,mul_assoc]

theorem mode_circle (D : Op I) (V : UNI I) (z : I → ℂ)
    (diag : D = V.val * Matrix.diagonal z * star V.val)
    (gw : D + star D = D * star D + D * star D) :
    ∀ i, (z i).re = Complex.normSq (z i) := by
  have e := congrArg (fun M => star V.val * (M * V.val)) gw
  rw [add_mul,add_mul,mul_assoc D (star D),star_action D V z diag,
      ← mul_assoc D V.val,mode_action D V z diag] at e
  simp only [mul_add] at e
  simp only [← mul_assoc,V.property.1,one_mul,Matrix.diagonal_mul_diagonal] at e
  intro i
  have u := congrArg (fun A : Op I => (A i i).re) e
  simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Complex.add_re,
    Complex.star_def, Complex.conj_re, Complex.mul_conj, Complex.ofReal_re] at u
  linarith

theorem mode_even (D C : Op I) (V : UNI I) (z : I → ℂ)
    (diag : D = V.val * Matrix.diagonal z * star V.val)
    (self : Dᵀ * C = C * D) (ori : pf C Finset.univ = 1) (a : ℂ) :
    Even (Finset.univ.filter (fun i => z i = a)).card := by
  let K := V.valᵀ * C * V.val
  have hk : Matrix.diagonal z * K = K * Matrix.diagonal z := by
    have eq := mode_action D V z diag
    have et := congrArg Matrix.transpose eq
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.diagonal_transpose] at et
    unfold K
    rw [← mul_assoc,← mul_assoc,← et,mul_assoc _ Dᵀ,self,mul_assoc,mul_assoc,eq]
    simp only [mul_assoc]
  have kp : pf K Finset.univ ≠ 0 := by
    have h := pf_cov V.valᵀ C
    rw [Matrix.transpose_transpose,Matrix.det_transpose,ori,mul_one] at h
    have hd := congrArg Matrix.det V.property.2
    rw [Matrix.det_mul,Matrix.det_one] at hd
    exact h.symm ▸ left_ne_zero_of_mul (hd.trans_ne one_ne_zero)
  let r := fun i => if z i = a then (-1 : ℂ) else 1
  have preserve : Matrix.diagonal r * K * (Matrix.diagonal r)ᵀ = K := by
    ext i j
    rw [Matrix.diagonal_transpose,Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases eq : z i = z j
    · simp only [r,eq]
      split <;> ring
    · have h := congrArg (fun M : Op I => M i j) hk
      simp only [Matrix.diagonal_mul,Matrix.mul_diagonal] at h
      have hz : K i j = 0 := by
        by_contra hn
        exact eq (mul_right_cancel₀ hn (h.trans (mul_comm _ _)))
      simp [hz]
  have det := pf_cov (Matrix.diagonal r) K
  rw [preserve,Matrix.det_diagonal] at det
  have t : ∏ i, r i = 1 := mul_right_cancel₀ kp (det.symm.trans (one_mul _).symm)
  apply (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℂ) ≠ 1)).mp
  rw [← Finset.prod_const,Finset.prod_filter]
  exact t

theorem mode_conj (D G : Op I) (V : UNI I) (z : I → ℂ)
    (diag : D = V.val * Matrix.diagonal z * star V.val)
    (sq : G * G = 1) (ch : D * G = G * star D) (a : ℂ) :
    (Finset.univ.filter (fun i => z i = star a)).card =
      (Finset.univ.filter (fun i => z i = a)).card := by
  let L := star V.val * G * V.val
  have ls : L * L = 1 := by
    unfold L
    simp only [mul_assoc]
    rw [← mul_assoc V.val (star V.val),V.property.2,one_mul,← mul_assoc G G,sq,one_mul,V.property.1]
  have lk : Matrix.diagonal z * L = L * Matrix.diagonal (fun i => star (z i)) := by
    have eq : star V.val * D = Matrix.diagonal z * star V.val := by
      rw [diag,← mul_assoc,← mul_assoc,V.property.1,one_mul]
    unfold L
    rw [← mul_assoc,← mul_assoc,← eq,mul_assoc _ D,ch]
    simp only [mul_assoc,star_action D V z diag]
  let E := fun t : ℂ => Matrix.diagonal (fun i => if z i = t then (1:ℂ) else 0)
  have flip : E (star a) * L = L * E a := by
    ext i j
    simp only [E,Matrix.diagonal_mul,Matrix.mul_diagonal]
    by_cases eq : z i = star (z j)
    · simp only [eq,star_inj,ite_mul,mul_ite,one_mul,mul_one,mul_zero,zero_mul]
    · have h := congrArg (fun M : Op I => M i j) lk
      simp only [Matrix.diagonal_mul,Matrix.mul_diagonal] at h
      have hz : L i j = 0 := by
        by_contra hn
        exact eq (mul_right_cancel₀ hn (h.trans (mul_comm _ _)))
      simp [hz]
  have t' : (E a).trace = (E (star a)).trace := by
    rw [← mul_one (E (star a)),← ls,← mul_assoc,flip,Matrix.trace_mul_comm,
      ← mul_assoc,ls,one_mul]
  simp only [E,Matrix.trace_diagonal,Finset.sum_boole] at t'
  exact_mod_cast t'.symm

#print axioms pf_det
#print axioms pf_cov
#print axioms star_diag
#print axioms mode_action
#print axioms star_action
#print axioms mode_circle
#print axioms mode_even
#print axioms mode_conj
end Actual1655.Spectral
