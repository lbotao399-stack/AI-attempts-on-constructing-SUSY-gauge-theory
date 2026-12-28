import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
namespace XuGap.NativeBandDeterminantFloor947
noncomputable section
open scoped Matrix InnerProductSpace BigOperators
variable {I:Type*} [Fintype I] [DecidableEq I]

theorem euc_mul (A B:Matrix I I ℂ) (x:EuclideanSpace ℂ I):
    Matrix.toEuclideanLin (A*B) x=Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x):=by
  ext i
  simp only [Matrix.toEuclideanLin_apply]
  change ((A*B)*ᵥ (fun j=>x j)) i=(A*ᵥ (B*ᵥ fun j=>x j)) i
  rw [Matrix.mulVec_mulVec]

theorem gram_eigenvalue_floor (B:Matrix I I ℂ) (c:ℝ) (hc:0≤c)
    (hGap:∀ x:EuclideanSpace ℂ I,c*‖x‖≤‖Matrix.toEuclideanLin B x‖) (i:I):
    c^2≤(Matrix.isHermitian_transpose_mul_self B).eigenvalues i:=by
  let hA:=Matrix.isHermitian_transpose_mul_self B
  let x:=hA.eigenvectorBasis i
  let lam:=hA.eigenvalues i
  have hx:‖x‖=1:=hA.eigenvectorBasis.orthonormal.1 i
  have he:Matrix.toEuclideanLin (Bᴴ*B) x=(lam:ℂ) • x:=by
    ext j
    rw [Matrix.toEuclideanLin_apply]
    change ((Bᴴ*B)*ᵥ (fun k=>x k)) j=(lam:ℂ)*x j
    have h:=congrFun (hA.mulVec_eigenvectorBasis i) j
    simpa [Pi.smul_apply,RCLike.real_smul_eq_coe_smul,smul_eq_mul] using h
  have hnorm:‖Matrix.toEuclideanLin B x‖^2=lam:=by
    have h:⟪Matrix.toEuclideanLin B x,Matrix.toEuclideanLin B x⟫_ℂ=(lam:ℂ):=by
      rw [←LinearMap.adjoint_inner_right,←Matrix.toEuclideanLin_conjTranspose_eq_adjoint,←euc_mul,he,
        inner_smul_right,inner_self_eq_norm_sq_to_K,hx]
      norm_num
    rw [inner_self_eq_norm_sq_to_K] at h
    have hr:=congrArg Complex.re h
    simpa [pow_two,Complex.mul_re] using hr
  have hg:=hGap x
  rw [hx,mul_one] at hg
  have hs:=pow_le_pow_left₀ hc hg 2
  rw [hnorm] at hs
  exact hs

/-- Exact product lower for a square map whose true smallest
singular ratio is bounded below. Applied after the original BWstat
paired map is represented in its true orthonormal bases. -/
theorem determinant_norm_floor (B:Matrix I I ℂ) (c:ℝ) (hc:0≤c)
    (hGap:∀ x:EuclideanSpace ℂ I,c*‖x‖≤‖Matrix.toEuclideanLin B x‖):
    c^(Fintype.card I)≤‖B.det‖:=by
  let hA:=Matrix.isHermitian_transpose_mul_self B
  have hl (i:I):c^2≤hA.eigenvalues i:=gram_eigenvalue_floor B c hc hGap i
  have hn (i:I):0≤hA.eigenvalues i:=(sq_nonneg c).trans (hl i)
  have hp:(c^2)^(Fintype.card I)≤∏ i,hA.eigenvalues i:=by
    calc
      _=∏ _i:I,c^2:=by simp
      _≤_:=Finset.prod_le_prod (fun i _=>sq_nonneg c) (fun i _=>hl i)
  have hnorm:‖(Bᴴ*B).det‖=‖B.det‖^2:=by
    rw [Matrix.det_mul,Matrix.det_conjTranspose,norm_mul,norm_star,pow_two]
  have hnorm2:‖(Bᴴ*B).det‖=∏ i,hA.eigenvalues i:=by
    rw [hA.det_eq_prod_eigenvalues,norm_prod]
    apply Finset.prod_congr rfl
    intro i _
    change ‖(hA.eigenvalues i:ℂ)‖=hA.eigenvalues i
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn i)]
  rw [←hnorm2,hnorm,←pow_mul,mul_comm 2, pow_mul] at hp
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hp

end
end XuGap.NativeBandDeterminantFloor947
#print axioms XuGap.NativeBandDeterminantFloor947.euc_mul
#print axioms XuGap.NativeBandDeterminantFloor947.gram_eigenvalue_floor
#print axioms XuGap.NativeBandDeterminantFloor947.determinant_norm_floor
