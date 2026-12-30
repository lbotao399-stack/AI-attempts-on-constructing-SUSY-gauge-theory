import OriginalActualFrameProjectedHessian851
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! Same actual mean-zero completed frame Hessian. The induced
infinity norm is exactly the maximum physical absolute row sum;
the small projected pair error therefore produces a convergent
actual inverse with volume independent row and column budgets. -/
namespace XuGap.ActualFrameHessianPrice851
open ActualRowColQuadratic851 Matrix
open scoped BigOperators Matrix.Norms.Operator NNReal
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

omit [Nonempty I] in theorem rowCapNorm (A:Matrix (Slot I) (Slot I) ℝ)(K:ℝ)(hK:0≤K)
    (h:rowCap A K):‖A‖≤K:=by
  rw [Matrix.linfty_opNorm_def]
  let k:ℝ≥0:=⟨K,hK⟩
  change (↑(Finset.univ.sup fun i:Slot I=>∑ j:Slot I,‖A i j‖₊):ℝ)≤(k:ℝ)
  exact_mod_cast (Finset.sup_le fun i _=>show ∑ j:Slot I,‖A i j‖₊≤k by
    apply NNReal.coe_le_coe.mp
    push_cast
    simpa only [Real.norm_eq_abs,show (k:ℝ)=K from rfl] using h i)

omit [Nonempty I] in theorem normRowCap (A:Matrix (Slot I) (Slot I) ℝ)(K:ℝ)(h:‖A‖≤K):rowCap A K:=by
  intro i
  calc
    ∑ j:Slot I,|A i j|=↑(∑ j:Slot I,‖A i j‖₊:ℝ≥0):=by simp [Real.norm_eq_abs]
    _≤(↑(Finset.univ.sup fun i:Slot I=>∑ j:Slot I,‖A i j‖₊):ℝ):=by
      exact_mod_cast (Finset.le_sup (f:=fun i:Slot I=>∑ j:Slot I,‖A i j‖₊) (Finset.mem_univ i))
    _=‖A‖:=(Matrix.linfty_opNorm_def _).symm
    _≤K:=h

theorem actualFrameInverseCaps (P:I→I→Slot I→Slot I→ℝ)(C:ℝ)(hc:0≤C)(hsmall:4*C<1)
    (hrow:∀x y u,∑v:Slot I,|P x y u v|≤C)
    (hsupp:∀x y u v,u.1≠x→u.1≠y→P x y u v=0)
    (hsym:∀x y u v,P x y u v=P x y v u):
    rowCap (actualFrameHessian P)⁻¹ ((2-8*C)⁻¹) ∧
    colCap (actualFrameHessian P)⁻¹ ((2-8*C)⁻¹):=by
  obtain ⟨hr,_⟩:=actualProjectedErrCaps P C hc hrow hsupp hsym
  have hE:=rowCapNorm (projectedErr P) (8*C) (by positivity) hr
  let T:Matrix (Slot I) (Slot I) ℝ:=(-1/2:ℝ)•projectedErr P
  have hT:‖T‖≤4*C:=by dsimp [T];rw [norm_smul,Real.norm_eq_abs,abs_of_nonpos (by norm_num: (-1/2:ℝ)≤0)];linarith
  have hT1:=hT.trans_lt hsmall
  have hH:(1/2:ℝ)•actualFrameHessian P=1-T:=by unfold actualFrameHessian T;module
  have hinv:(actualFrameHessian P)⁻¹=(1/2:ℝ)•(∑' n:ℕ,T^n):=by
    apply Matrix.inv_eq_right_inv
    rw [mul_smul_comm,←smul_mul_assoc,hH]
    exact mul_neg_geom_series T hT1
  have hS:Summable (fun n:ℕ=>‖T^n‖):=(summable_geometric_of_lt_one (by positivity:0≤4*C) hsmall).of_nonneg_of_le
      (fun _=>norm_nonneg _) (fun n=>(norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hT n))
  have hB:‖(actualFrameHessian P)⁻¹‖≤(2-8*C)⁻¹:=by
    rw [hinv,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num:(0:ℝ)<1/2)]
    calc
      _≤(1/2:ℝ)*(∑' n:ℕ,‖T^n‖):=mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hS) (by norm_num)
      _≤(1/2:ℝ)*(∑' n:ℕ,(4*C)^n):=mul_le_mul_of_nonneg_left (hS.tsum_le_tsum
        (fun n=>(norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hT n))
        (summable_geometric_of_lt_one (by positivity) hsmall)) (by norm_num)
      _=_:=by
        rw [tsum_geometric_of_lt_one (by positivity) hsmall]
        rw [show 2-8*C=2*(1-4*C) by ring,_root_.mul_inv_rev]
        ring
  have hR:=normRowCap _ _ hB
  refine ⟨hR,?_⟩
  have hh:(actualFrameHessian P)ᵀ=actualFrameHessian P:=by
    unfold actualFrameHessian projectedErr
    simp only [Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_one,Matrix.transpose_mul,
      meanPSymmetric,scaledErrSymmetric P hsym]
    rw [mul_assoc]
  have he:((actualFrameHessian P)⁻¹)ᵀ=(actualFrameHessian P)⁻¹:=by rw [Matrix.transpose_nonsing_inv,hh]
  have ht:rowCap ((actualFrameHessian P)⁻¹)ᵀ ((2-8*C)⁻¹):=by rw [he];exact hR
  exact ht

end
end XuGap.ActualFrameHessianPrice851
#print axioms XuGap.ActualFrameHessianPrice851.rowCapNorm
#print axioms XuGap.ActualFrameHessianPrice851.normRowCap
#print axioms XuGap.ActualFrameHessianPrice851.actualFrameInverseCaps
