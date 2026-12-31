import ActualOldE2TraceNativeSpinColorPrice432
import XuGap.ActualU1AdjointAlgebraU01

/-! Literal actual native E1 clover entry price on its true
complete local leaf chord tests. Generic finite Hilbert entry
bound applied only to actual 2×2/4×4 matrices here.
No replacement curvature, no differentiation of hard guard.
Source-only. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
  XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix Matrix.L2OpNorm
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualOldFiniteMatrixEntryNorm432 {ι:Type*}[Fintype ι][DecidableEq ι]
    (A:Matrix ι ι ℂ)(i j:ι):‖A i j‖≤‖A‖:=by
  classical
  let v:=EuclideanSpace.basisFun ι ℂ j
  have hv:‖v‖=1:=(EuclideanSpace.basisFun ι ℂ).orthonormal.norm_eq_one j
  let w:EuclideanSpace ℂ ι:=(EuclideanSpace.equiv ι ℂ).symm (A *ᵥ (WithLp.equiv 2 _ v))
  have hw:‖w‖≤‖A‖:=by simpa [w,hv] using Matrix.l2_opNorm_mulVec A v
  have he:∀i:ι,w i=A i j:=by
    intro i
    simp [w,v,Matrix.mulVec,EuclideanSpace.basisFun_apply]
  have hs:‖A i j‖^2≤‖w‖^2:=by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [he]
    exact Finset.single_le_sum (fun i _=>sq_nonneg _) (Finset.mem_univ i)
  nlinarith [norm_nonneg (A i j),norm_nonneg w,norm_nonneg A]

theorem actualOldColorBasisOpNorm432(a:Fin 3):‖colorBasis a‖=1:=by
  apply unitary_norm
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [colorBasis,Matrix.mul_apply,Fin.sum_univ_two]

theorem actualOldGammaSpinOpNorm432(a:Fin 4):‖gammaSpin a‖=1:=by
  apply unitary_norm
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [gammaSpin,Matrix.mul_apply,Fin.sum_univ_four]

theorem actualOldGammaBivectorNorm432(ρ σ:Fin 4):‖gammaBivector ρ σ‖≤1:=by
  unfold gammaBivector
  rw [norm_smul,show ‖(1/2:ℂ)‖=1/2 by norm_num]
  have h:‖gammaSpin ρ*gammaSpin σ-gammaSpin σ*gammaSpin ρ‖≤2:=by
    refine (norm_sub_le _ _).trans ?_
    have h1:‖gammaSpin ρ*gammaSpin σ‖≤1:=by
      simpa [actualOldGammaSpinOpNorm432] using norm_mul_le (gammaSpin ρ) (gammaSpin σ)
    have h2:‖gammaSpin σ*gammaSpin ρ‖≤1:=by
      simpa [actualOldGammaSpinOpNorm432] using norm_mul_le (gammaSpin σ) (gammaSpin ρ)
    linarith
  linarith

theorem actualOldCloverNorm432(U:Config n)(x:Site n)(ρ σ:Fin 4)(t:ℝ)(ht:0≤t)
    (hLeaf:∀p:Fin 4,‖holonomy U x (cloverLeaves ρ σ p)-1‖≤t):
    ‖clover U x ρ σ‖≤t:=by
  unfold clover
  rw [norm_smul,show ‖(1/8:ℂ)‖=1/8 by norm_num]
  have hOne:∀p:Fin 4,‖holonomy U x (cloverLeaves ρ σ p)-
      star (holonomy U x (cloverLeaves ρ σ p))‖≤2*t:=by
    intro p
    let A:=holonomy U x (cloverLeaves ρ σ p)
    rw [show A-star A=(A-1)-star(A-1) by simp;noncomm_ring]
    exact (norm_sub_le _ _).trans (by rw [norm_star];linarith [hLeaf p])
  have hSum:‖∑p:Fin 4,(holonomy U x (cloverLeaves ρ σ p)-
      star (holonomy U x (cloverLeaves ρ σ p)))‖≤8*t:=by
    refine (norm_sum_le _ _).trans ?_
    simpa [Finset.sum_const,nsmul_eq_mul] using (Finset.sum_le_sum fun p _=>hOne p)
  linarith

theorem actualOldCurvatureCoordBound432(U:Config n)(x:Site n)(ρ σ:Fin 4)(a:Fin 3)
    (t:ℝ)(ht:0≤t)(hLeaf:∀p:Fin 4,‖holonomy U x (cloverLeaves ρ σ p)-1‖≤t):
    |curvatureCoord U x ρ σ a|≤2*t:=by
  let A:=physicalGenerator a*clover U x ρ σ
  have hA:‖A‖≤(1/2)*t:=by
    refine (norm_mul_le _ _).trans ?_
    unfold physicalGenerator
    rw [norm_smul,actualOldColorBasisOpNorm432,show ‖(-1/2:ℂ)‖=1/2 by norm_num,mul_one]
    exact mul_le_mul_of_nonneg_left (actualOldCloverNorm432 U x ρ σ t ht hLeaf) (by norm_num)
  have hTrace:‖Matrix.trace A‖≤2*‖A‖:=by
    refine (norm_sum_le _ _).trans ?_
    calc
      _≤∑i:Fin 2,‖A‖:=Finset.sum_le_sum fun i _=>actualOldFiniteMatrixEntryNorm432 A i i
      _=_:=by simp [Finset.sum_const,nsmul_eq_mul]
  unfold curvatureCoord traceReal
  rw [abs_mul,abs_of_nonpos (by norm_num : (-2:ℝ)≤0),neg_neg]
  have hRe:|(Matrix.trace A).re|≤‖Matrix.trace A‖:=Complex.abs_re_le_norm _
  linarith

/-- Literal fixed sixteen ordered bivector terms, half once.
The full protected leave chord list is required, including
all four leaves for each oriented (ρ,σ). -/
theorem actualOldCurvatureSpinEntryBound432(U:Config n)(x:Site n)(a:Fin 3)
    (t:ℝ)(ht:0≤t)
    (hLeaf:∀ρ σ p:Fin 4,‖holonomy U x (cloverLeaves ρ σ p)-1‖≤t)
    (i j:Fin 4):‖curvatureSpin U x a i j‖≤16*t:=by
  have hCoord:∀ρ σ:Fin 4,‖(curvatureCoord U x ρ σ a:ℂ)‖≤2*t:=by
    intro ρ σ
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact actualOldCurvatureCoordBound432 U x ρ σ a t ht (hLeaf ρ σ)
  have hSpin:‖curvatureSpin U x a‖≤16*t:=by
    unfold curvatureSpin
    rw [norm_smul,show ‖(1/2:ℂ)‖=1/2 by norm_num]
    have hSum:‖∑ρ:Fin 4,∑σ:Fin 4,
      (curvatureCoord U x ρ σ a:ℂ) • gammaBivector ρ σ‖≤32*t:=by
      calc
        _≤∑ρ:Fin 4,∑σ:Fin 4,‖(curvatureCoord U x ρ σ a:ℂ) • gammaBivector ρ σ‖:=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ _=>norm_sum_le _ _)
        _≤∑ρ:Fin 4,∑σ:Fin 4,2*t:=by
          apply Finset.sum_le_sum;intro ρ _
          apply Finset.sum_le_sum;intro σ _
          rw [norm_smul]
          exact (mul_le_of_le_one_right (norm_nonneg _) (actualOldGammaBivectorNorm432 ρ σ)).trans (hCoord ρ σ)
        _=_:=by simp [Finset.sum_const,nsmul_eq_mul];ring
    linarith
  exact (actualOldFiniteMatrixEntryNorm432 _ i j).trans hSpin

end
end XuGap.ActualMicroscopicRowsU01
