import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecificLimits.Normed
set_option linter.unusedSectionVars false
namespace XuGap.ActualU1MatrixSpectralU01
noncomputable section
open scoped Matrix BigOperators Matrix.L2OpNorm InnerProductSpace ComplexOrder
open Complex Finset
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
abbrev Op (I : Type*) := Matrix I I ℂ

theorem unitary_norm (U : Op I) (h : star U*U=1) : ‖U‖=1 := by
  have hu:=Matrix.l2_opNorm_conjTranspose_mul_self U
  change ‖star U*U‖=‖U‖*‖U‖ at hu
  rw [h,norm_one] at hu
  nlinarith [norm_nonneg U]

theorem diagonal_norm_le (d : I→ℂ) (r : ℝ) (hr:0≤r) (hd:∀ i,‖d i‖≤r) :
    ‖(Matrix.diagonal d : Op I)‖≤r := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hr
  intro x
  apply le_of_sq_le_sq _ (mul_nonneg hr (norm_nonneg _))
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,PiLp.norm_sq_eq_of_L2]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  change ‖(Matrix.toEuclideanLin (Matrix.diagonal d) x) i‖^2≤r^2*‖x i‖^2
  rw [Matrix.toEuclideanLin_apply]
  change ‖(Matrix.diagonal d *ᵥ (fun j => x j)) i‖^2≤_
  rw [Matrix.mulVec_diagonal,norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith [hd i,norm_nonneg (d i)]) (sq_nonneg _)

theorem hermitian_norm_le (A : Op I) (hA : A.IsHermitian) (r : ℝ) (hr:0≤r)
    (hs : ∀ i, |hA.eigenvalues i|≤r) : ‖A‖≤r := by
  let U : Op I := hA.eigenvectorUnitary.val
  have hu : ‖U‖=1 := unitary_norm U hA.eigenvectorUnitary.property.1
  have hdiag : ‖Matrix.diagonal (fun i => (hA.eigenvalues i:ℂ))‖≤r :=
    diagonal_norm_le _ r hr (fun i => by simpa [Complex.norm_real,Real.norm_eq_abs] using hs i)
  rw [hA.spectral_theorem]
  change ‖U*Matrix.diagonal (fun i => (hA.eigenvalues i:ℂ))*star U‖≤r
  calc
    _ ≤ ‖U*Matrix.diagonal (fun i => (hA.eigenvalues i:ℂ))‖*‖star U‖ := norm_mul_le _ _
    _ ≤ (‖U‖*r)*‖star U‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hdiag (norm_nonneg _))
    _ = r := by rw [norm_star,hu,one_mul,mul_one]

theorem trace_eigenvalues (A : Op I) (hA : A.IsHermitian) :
    (Matrix.trace A).re=∑ i,hA.eigenvalues i := by
  let U : Op I := hA.eigenvectorUnitary.val
  conv_lhs => rw [hA.spectral_theorem]
  change (Matrix.trace (U*Matrix.diagonal (fun i => (hA.eigenvalues i:ℂ))*star U)).re=_
  rw [Matrix.trace_mul_comm,←mul_assoc,show star U*U=1 from hA.eigenvectorUnitary.property.1,one_mul]
  simp [Matrix.trace,Matrix.diag,Matrix.diagonal_apply,RCLike.ofReal_re]

theorem posSemidef_norm_le_trace (A : Op I) (hA : A.PosSemidef) : ‖A‖≤(Matrix.trace A).re := by
  rw [trace_eigenvalues A hA.1]
  apply hermitian_norm_le A hA.1
  · exact Finset.sum_nonneg (fun i _ => hA.eigenvalues_nonneg i)
  · intro i
    rw [abs_of_nonneg (hA.eigenvalues_nonneg i)]
    exact Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i)

theorem norm_sq_le_trace_star_mul (A : Op I) : ‖A‖^2≤(Matrix.trace (star A*A)).re := by
  have he:=Matrix.l2_opNorm_conjTranspose_mul_self A
  change ‖star A*A‖=‖A‖*‖A‖ at he
  rw [pow_two,←he]
  exact posSemidef_norm_le_trace (star A*A) (Matrix.posSemidef_conjTranspose_mul_self A)

#print axioms diagonal_norm_le
#print axioms hermitian_norm_le
#print axioms trace_eigenvalues
#print axioms norm_sq_le_trace_star_mul
end
end XuGap.ActualU1MatrixSpectralU01

-- Explicit audit-only public helper reports; original proof bodies unchanged.
#print axioms XuGap.ActualU1MatrixSpectralU01.posSemidef_norm_le_trace
#print axioms XuGap.ActualU1MatrixSpectralU01.unitary_norm
