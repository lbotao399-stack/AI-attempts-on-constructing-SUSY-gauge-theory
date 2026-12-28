import XuGap.ActualFiniteSU2OverlapU01
import XuGap.ActualU1MatrixSpectralU01
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecificLimits.Normed
set_option linter.unusedSectionVars false
namespace XuGap.ActualU1PolarityConvergenceU01
noncomputable section
open scoped Matrix BigOperators Matrix.L2OpNorm ComplexOrder
open ActualU1MatrixSpectralU01
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
abbrev Mat (I : Type*) := Matrix I I ℂ

theorem eigen_abs_le_norm (A : Mat I) (hA : A.IsHermitian) (i : I) :
    |hA.eigenvalues i|≤‖A‖ := by
  have h := Matrix.l2_opNorm_mulVec A (hA.eigenvectorBasis i)
  change ‖(EuclideanSpace.equiv I ℂ).symm (A *ᵥ ((WithLp.equiv 2 (I → ℂ)) (hA.eigenvectorBasis i)))‖≤_ at h
  rw [hA.mulVec_eigenvectorBasis] at h
  change ‖(hA.eigenvalues i:ℝ) • hA.eigenvectorBasis i‖≤
    ‖A‖*‖hA.eigenvectorBasis i‖ at h
  simpa [norm_smul,Real.norm_eq_abs,hA.eigenvectorBasis.orthonormal.norm_eq_one] using h

theorem psd_slack_norm (P : Mat I) (hP : P.PosSemidef) (hn : ‖P‖≤48) :
    ‖(1:Mat I)-(1/256:ℂ) • (1+P)‖≤255/256 := by
  let U : Mat I := hP.1.eigenvectorUnitary.val
  have hUL : star U*U=1 := hP.1.eigenvectorUnitary.property.1
  have hUR : U*star U=1 := hP.1.eigenvectorUnitary.property.2
  have hUn := unitary_norm U hUL
  let d : I→ℂ := fun i => ((1-(1+hP.1.eigenvalues i)/256:ℝ):ℂ)
  have hd : ∀ i,‖d i‖≤255/256 := by
    intro i
    have h0 := hP.eigenvalues_nonneg i
    have h1 := (eigen_abs_le_norm P hP.1 i).trans hn
    rw [abs_of_nonneg h0] at h1
    change ‖((1-(1+hP.1.eigenvalues i)/256:ℝ):ℂ)‖≤_
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    linarith
  have hdiag := diagonal_norm_le d (255/256) (by norm_num) hd
  have hdm : Matrix.diagonal d =
      (1:Mat I)-(1/256:ℂ) • (1+Matrix.diagonal (fun i=>(hP.1.eigenvalues i:ℂ))) := by
    ext i j
    by_cases hij : i=j
    · subst j
      simp [d,Matrix.one_apply]
      ring
    · simp [d,Matrix.one_apply,hij]
  have hEq : (1:Mat I)-(1/256:ℂ) • (1+P)=U*Matrix.diagonal d*star U := by
    rw [hdm]
    rw [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,mul_one,hUR]
    rw [show U*Matrix.diagonal (fun i=>(hP.1.eigenvalues i:ℂ))*star U=P from
      hP.1.spectral_theorem.symm]
  rw [hEq]
  calc
    _ ≤ ‖U*Matrix.diagonal d‖*‖star U‖ := norm_mul_le _ _
    _ ≤ (‖U‖*(255/256))*‖star U‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hdiag (norm_nonneg _))
    _ = _ := by rw [norm_star,hUn,one_mul,mul_one]

/-- With the actual donor Gram decomposition and the weaker 1/40 adjoint
cap (error at most 30/40), the literal slack has uniform norm <1. -/
theorem slack_norm_from_gram (H P E : Mat I) (hP : P.PosSemidef)
    (hp : ‖P‖≤48) (hE : ‖E‖≤3/4) (he : H^2=1+P+E) :
    ‖(1:Mat I)-(1/256:ℂ) • H^2‖≤1023/1024 := by
  rw [he,smul_add,←sub_sub]
  calc
    _ ≤ ‖(1:Mat I)-(1/256:ℂ) • (1+P)‖+‖(1/256:ℂ) • E‖ := norm_sub_le _ _
    _ ≤ 255/256+(1/256)*(3/4) := by
      apply add_le_add (psd_slack_norm P hP hp)
      rw [norm_smul,show ‖(1/256:ℂ)‖=1/256 by norm_num]
      exact mul_le_mul_of_nonneg_left hE (by norm_num)
    _ = _ := by norm_num

theorem hermitian_gap_from_slack (H : Mat I) (hH : H.IsHermitian)
    (h : ‖(1:Mat I)-(1/256:ℂ) • H^2‖≤1023/1024) (i:I) :
    (1/4:ℝ)≤(hH.eigenvalues i)^2 := by
  let v := hH.eigenvectorBasis i
  have hv : ‖v‖=1 := hH.eigenvectorBasis.orthonormal.norm_eq_one i
  have hHv := hH.mulVec_eigenvectorBasis i
  have hHv2 : H^2 *ᵥ (fun j => v j)=(hH.eigenvalues i)^2 • (fun j => v j) := by
    rw [pow_two,←Matrix.mulVec_mulVec]
    change H*ᵥ (H*ᵥ ⇑(hH.eigenvectorBasis i))=_
    rw [hHv,Matrix.mulVec_smul,hHv,smul_smul,pow_two]
    rfl
  have hb := Matrix.l2_opNorm_mulVec ((1:Mat I)-(1/256:ℂ) • H^2) v
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec_assoc,hHv2] at hb
  have hvec : (fun j => v j) - (1/256:ℂ) • ((hH.eigenvalues i)^2 • (fun j => v j)) =
      ((1-(hH.eigenvalues i)^2/256:ℝ):ℂ) • (fun j => v j) := by
    ext j
    simp
    ring
  rw [hvec] at hb
  change ‖((1-(hH.eigenvalues i)^2/256:ℝ):ℂ) • v‖≤
    ‖(1:Mat I)-(1/256:ℂ) • H^2‖*‖v‖ at hb
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,hv,mul_one,mul_one] at hb
  have hh := (le_abs_self (1-(hH.eigenvalues i)^2/256)).trans (hb.trans h)
  linarith

open ActualFiniteSU2OverlapU01
theorem signCoeff_nonneg (k:ℕ) : 0≤signCoeff k := by
  induction k with
  | zero => simp [signCoeff]
  | succ k ih => rw [signCoeff]; positivity

theorem signCoeff_le_one (k:ℕ) : signCoeff k≤1 := by
  induction k with
  | zero => simp [signCoeff]
  | succ k ih =>
    rw [signCoeff]
    have h : ((k:ℝ)+1/2)/((k:ℝ)+1)≤1 := (div_le_one (by positivity)).mpr (by linarith)
    exact (mul_le_of_le_one_left (signCoeff_nonneg k) h).trans ih

theorem polarity_series_summable {n:ℕ} [NeZero n] (H : ActualFiniteSU2OverlapU01.Op n)
    (h : ‖slack H‖≤1023/1024) :
    Summable (fun k:ℕ => (signCoeff k:ℂ) • (slack H)^k) := by
  have hq : ‖slack H‖<1 := h.trans_lt (by norm_num)
  apply (summable_geometric_of_lt_one (norm_nonneg (slack H)) hq).of_norm_bounded
  intro k
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (signCoeff_nonneg k)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (signCoeff_le_one k)).trans (norm_pow_le _ _)

#print axioms psd_slack_norm
#print axioms slack_norm_from_gram
#print axioms hermitian_gap_from_slack
#print axioms signCoeff_nonneg
#print axioms signCoeff_le_one
#print axioms polarity_series_summable
end
end XuGap.ActualU1PolarityConvergenceU01

-- Explicit audit-only public helper reports; original proof bodies unchanged.
#print axioms XuGap.ActualU1PolarityConvergenceU01.eigen_abs_le_norm
