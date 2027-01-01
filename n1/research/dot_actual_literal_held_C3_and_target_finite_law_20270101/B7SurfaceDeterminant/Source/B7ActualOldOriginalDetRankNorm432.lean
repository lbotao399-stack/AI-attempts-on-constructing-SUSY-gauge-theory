import B7ActualOldOriginalAPPlusQuotientBound432
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.Spectrum

/-! Surface-rank determinant norm, with algebraic multiplicity of zero
paying no factor. All dimensions explicit, no diagonalizability required. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 Polynomial
open scoped Matrix Matrix.Norms.L2Operator
variable {n:ℕ}[NeZero n]

theorem det_root_product_bound (s:Multiset ℂ)(T:ℝ)(hT:0≤T)
    (hs:∀z∈s,‖z‖≤T):
    ‖(s.map (fun z:ℂ=> -1-z)).prod‖≤(1+T)^(s.card-s.count 0):=by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have hz:=hs z (Multiset.mem_cons_self _ _)
    have hrest:∀w∈s,‖w‖≤T:=fun w hw=>hs w (Multiset.mem_cons_of_mem hw)
    simp only [Multiset.map_cons,Multiset.prod_cons,norm_mul,Multiset.card_cons]
    by_cases he:z=0
    · subst z
      simp [Multiset.count_cons,ih hrest]
    · have hcount:Multiset.count 0 (z::ₘs)=s.count 0:=Multiset.count_cons_of_ne (Ne.symm he) _
      rw [hcount]
      have hc:s.count 0≤s.card:=Multiset.count_le_card _ _
      have hexp:s.card+1-s.count 0=(s.card-s.count 0)+1:=by omega
      rw [hexp,pow_succ']
      have hn:‖(-1:ℂ)-z‖≤1+T:=by
        calc
          _≤‖(-1:ℂ)‖+‖z‖:=norm_sub_le _ _
          _≤1+T:=by simpa using hz
      exact mul_le_mul hn (ih hrest) (norm_nonneg _) (by linarith)

theorem actual_det_one_add_rank_norm (A:Op n):
    ‖(1+A).det‖≤(1+‖A‖)^A.rank:=by
  classical
  have hp:A.charpoly.Monic:=Matrix.charpoly_monic A
  have hs:A.charpoly.Splits:=IsAlgClosed.splits _
  have hev:A.charpoly.eval (-1)=(-(1+A)).det:=by
    rw [Matrix.eval_charpoly]
    congr 1
    ext i j
    simp [Matrix.scalar,Matrix.one_apply,Matrix.diagonal_apply]
    split <;> ring
  have hn:‖A.charpoly.eval (-1)‖=‖(1+A).det‖:=by
    rw [hev,Matrix.det_neg,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  rw [←hn,hs.eval_eq_prod_roots_of_monic hp]
  have hb:=det_root_product_bound A.charpoly.roots ‖A‖ (norm_nonneg _) (fun z hz=>
    spectrum.norm_le_norm_of_mem (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr ((Polynomial.mem_roots hp.ne_zero).mp hz)))
  refine hb.trans (pow_le_pow_right₀ (by linarith [norm_nonneg A]) ?_)
  have hk:=LinearMap.finrank_eigenspace_le A.mulVecLin (0:ℂ)
  rw [Module.End.eigenspace_zero,Matrix.charpoly_mulVecLin,←Polynomial.count_roots] at hk
  have hr:=LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [←Matrix.rank,Module.finrank_fintype_fun_eq_card] at hr
  have hc:A.charpoly.roots.card≤Fintype.card (Slot n):=by
    exact A.charpoly.card_roots'.trans_eq (Matrix.charpoly_natDegree_eq_dim A)
  omega
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_det_one_add_rank_norm
