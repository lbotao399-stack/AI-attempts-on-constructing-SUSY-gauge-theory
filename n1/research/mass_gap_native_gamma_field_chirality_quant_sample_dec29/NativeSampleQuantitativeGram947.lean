import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace XuGap.NativeSampleQuantitativeGram947
noncomputable section
open scoped BigOperators InnerProductSpace ComplexConjugate
variable {I E:Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

omit [Fintype I] in
/-- Quantitative full finite column lower bound. A small entrywise
Gram error suffices for every linear combination, not only
linear independence or each separate sampled row. -/
theorem gram_column_norm (v:I→E) (ε:ℝ) (hε:ε≤1)
    (hGram:∀ p q,‖(if p=q then (1:ℂ) else 0)-⟪v p,v q⟫_ℂ‖≤ε) (p:I):
    ‖v p‖≤2:=by
  have h:=hGram p p
  rw [if_pos rfl,inner_self_eq_norm_sq_to_K] at h
  change ‖(1:ℂ)-(‖v p‖:ℂ)^2‖≤ε at h
  have hr:(1:ℂ)-(‖v p‖:ℂ)^2=((1-‖v p‖^2:ℝ):ℂ):=by push_cast; rfl
  rw [hr,Complex.norm_real,Real.norm_eq_abs] at h
  have hl:‖v p‖^2≤2:=by linarith [(abs_le.mp (h.trans hε)).1]
  nlinarith [norm_nonneg (v p)]

theorem coeff_l1_bound (v:I→E) (B ε:ℝ) (_hB:0≤B) (_hε:0≤ε)
    (hsmall:(Fintype.card I:ℝ)*ε≤1/2)
    (hcol:∀ p,‖v p‖≤B)
    (hGram:∀ p q,‖(if p=q then (1:ℂ) else 0)-⟪v p,v q⟫_ℂ‖≤ε)
    (c:I→ℂ):
    ∑ p:I,‖c p‖ ≤ 2*(Fintype.card I:ℝ)*B*‖∑ q:I,c q • v q‖:=by
  classical
  let S:=∑ q:I,‖c q‖
  let f:=∑ q:I,c q • v q
  have he (p:I):c p= (∑ q:I,c q*((if p=q then (1:ℂ) else 0)-⟪v p,v q⟫_ℂ))+⟪v p,f⟫_ℂ:=by
    unfold f
    rw [inner_sum]
    simp_rw [inner_smul_right,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_one,mul_zero]
    rw [Finset.sum_ite_eq]
    simp
  have hp (p:I):‖c p‖ ≤ ε*S+B*‖f‖:=by
    rw [he p]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · calc
        _ ≤ ∑ q:I,‖c q*((if p=q then (1:ℂ) else 0)-⟪v p,v q⟫_ℂ)‖:=norm_sum_le _ _
        _ ≤ ∑ q:I,‖c q‖*ε:=by
          apply Finset.sum_le_sum
          intro q _
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hGram p q) (norm_nonneg _)
        _=ε*S:=by rw [←Finset.sum_mul,mul_comm]
    · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hcol p) (norm_nonneg _))
  have hS:S≤(Fintype.card I:ℝ)*(ε*S+B*‖f‖):=by
    calc
      S ≤ ∑ _p:I, (ε*S+B*‖f‖) := Finset.sum_le_sum (fun p _ => hp p)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hS0:0≤S:=Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  have hh:=mul_le_mul_of_nonneg_right hsmall hS0
  change S≤2*(Fintype.card I:ℝ)*B*‖f‖
  nlinarith only [hS,hh]

/-- Uniform residual of each true sampled column gives the
operator bound on their whole span in native Hilbert norm. -/
theorem linearCombination_residual {F:Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A:E→ₗ[ℂ]F) (v:I→E) (B ε a:ℝ) (hB:0≤B) (hε:0≤ε) (ha:0≤a)
    (hsmall:(Fintype.card I:ℝ)*ε≤1/2) (hcol:∀ p,‖v p‖≤B)
    (hGram:∀ p q,‖(if p=q then (1:ℂ) else 0)-⟪v p,v q⟫_ℂ‖≤ε)
    (hA:∀ p,‖A (v p)‖≤a) (c:I→ℂ):
    ‖A (∑ p:I,c p • v p)‖≤(2*(Fintype.card I:ℝ)*B*a)*‖∑ p:I,c p • v p‖:=by
  rw [map_sum]
  simp_rw [map_smul]
  calc
    _≤∑ p:I,‖c p • A (v p)‖:=norm_sum_le _ _
    _≤∑ p:I,‖c p‖*a:=by
      apply Finset.sum_le_sum
      intro p _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hA p) (norm_nonneg _)
    _=(∑ p:I,‖c p‖)*a:=by rw [Finset.sum_mul]
    _≤(2*(Fintype.card I:ℝ)*B*‖∑ p:I,c p • v p‖)*a:=
      mul_le_mul_of_nonneg_right (coeff_l1_bound v B ε hB hε hsmall hcol hGram c) ha
    _=_:=by ring

end
end XuGap.NativeSampleQuantitativeGram947
#print axioms XuGap.NativeSampleQuantitativeGram947.coeff_l1_bound
#print axioms XuGap.NativeSampleQuantitativeGram947.linearCombination_residual

#print axioms XuGap.NativeSampleQuantitativeGram947.gram_column_norm
