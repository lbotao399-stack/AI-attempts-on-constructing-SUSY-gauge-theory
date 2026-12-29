import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
/-! Same exact eigenpair interval from literal inverse and rows. -/
noncomputable section
namespace XuGap.ActualU03SameInverseSpectrum948
open scoped BigOperators Matrix
open Matrix
variable {I K:Type*}[Fintype I][DecidableEq I][RCLike K]

omit [DecidableEq I] in
theorem row_component_bound (A:Matrix I I K) (v:I→K) (i:I) (B:ℝ)
    (hrow:∑ j,‖A i j‖≤B) (hv:∀ j,‖v j‖≤‖v i‖):
    ‖(A*ᵥv) i‖≤B*‖v i‖:=by
  change ‖∑ j,A i j*v j‖≤_
  calc
    _≤∑ j,‖A i j*v j‖:=norm_sum_le _ _
    _≤∑ j,‖A i j‖*‖v i‖:=Finset.sum_le_sum fun j _=>by rw [norm_mul];exact mul_le_mul_of_nonneg_left (hv j) (norm_nonneg _)
    _≤_:=by rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right hrow (norm_nonneg _)

theorem actual_row_eigenpair_interval (A Q:Matrix I I K)
    (hQA:Q*A=1) (B C:ℝ)(hC:0<C)
    (hAr:∀ i,∑ j,‖A i j‖≤B)(hQr:∀ i,∑ j,‖Q i j‖≤C)
    (j:I) (v:I→K)(l:ℝ)(hne:v≠0)(hAv:A*ᵥv=l • v)(hl0:0≤l):
    1/C≤l ∧ l≤B:=by
  classical
  have hl:0<l:=by
    by_contra h
    have hz:l=0:=le_antisymm (le_of_not_gt h) hl0
    apply hne
    have hQv:Q*ᵥ(A*ᵥv)=v:=by rw [Matrix.mulVec_mulVec,hQA,Matrix.one_mulVec]
    rw [hAv,hz,zero_smul,Matrix.mulVec_zero] at hQv
    exact hQv.symm
  obtain ⟨i,_,hi⟩:=Finset.exists_max_image (Finset.univ:Finset I) (fun i=>‖v i‖) ⟨j,Finset.mem_univ j⟩
  have hm:∀ k,‖v k‖≤‖v i‖:=fun k=>hi k (Finset.mem_univ k)
  have hp:0<‖v i‖:=by
    by_contra h
    have hv0:‖v i‖=0:=le_antisymm (le_of_not_gt h) (norm_nonneg _)
    apply hne
    funext k
    exact norm_eq_zero.mp (le_antisymm ((hm k).trans (le_of_eq hv0)) (norm_nonneg _))
  have ha:=row_component_bound A v i B (hAr i) hm
  rw [hAv,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos hl] at ha
  have hQa:l • (Q*ᵥv)=v:=by
    calc
      _=Q*ᵥ(l • v):=by
        exact (Matrix.mulVec_smul Q l v).symm
      _=Q*ᵥ(A*ᵥv):=by rw [hAv]
      _=_:=by rw [Matrix.mulVec_mulVec,hQA,Matrix.one_mulVec]
  have hqi:‖v i‖=l*‖(Q*ᵥv) i‖:=by
    have hh:=congrArg (fun w:I→K=>‖w i‖) hQa.symm
    simpa [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos hl] using hh
  have hq:=row_component_bound Q v i C (hQr i) hm
  have hle:‖v i‖≤l*C*‖v i‖:=by
    calc
      _=l*‖(Q*ᵥv) i‖:=hqi
      _≤l*(C*‖v i‖):=mul_le_mul_of_nonneg_left hq hl.le
      _=_:=by ring
  have h1:1≤l*C:=by
    apply (mul_le_mul_right hp).mp
    simpa [one_mul] using hle
  refine ⟨?_,(mul_le_mul_right hp).mp ha⟩
  exact (div_le_iff₀ hC).2 h1


end XuGap.ActualU03SameInverseSpectrum948
end
#print axioms XuGap.ActualU03SameInverseSpectrum948.row_component_bound
#print axioms XuGap.ActualU03SameInverseSpectrum948.actual_row_eigenpair_interval
