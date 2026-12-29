import XuGap.ActualStationaryScalarForceOccurrence948
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Actual ordered scalar Taylor force on the full countable action
roster. A single finite degree and physical coordinate window gives
the summable domination, so differentiation commutes with the original
absolute coefficient sum; no replacement finite array. -/
noncomputable section
namespace XuGap.ActualStationaryCountableScalarForce948
open scoped BigOperators
open Set
open XuGap.ActualStationaryScalarForceOccurrence948
variable {I Λ:Type*}[DecidableEq I]

theorem marked_force_at (k:ℕ) (p:Fin k→I) (c:ℝ) (x:I→ℝ) (e:I)(s:ℝ):
    HasDerivAt (fun t:ℝ=>markedWord k p c (fun i=>x i+t*(if i=e then 1 else 0)))
      (forceWord k p c (fun i=>x i+s*(if i=e then 1 else 0)) e) s:=by
  have h (i:Fin k):HasDerivAt (fun t:ℝ=>x (p i)+t*(if p i=e then 1 else 0))
      (if p i=e then 1 else 0) s:=by
    simpa using ((hasDerivAt_id s).mul_const (if p i=e then (1:ℝ) else 0)).const_add (x (p i))
  have hp:=HasDerivAt.finset_prod (u:=Finset.univ) (fun i _=>h i)
  have he:(∑ i:Fin k,(∏ j ∈ Finset.univ.erase i,(x (p j)+s*(if p j=e then 1 else 0)))*(if p i=e then 1 else 0))=
      ∑ i:Fin k,if p i=e then ∏ j ∈ Finset.univ.erase i,(x (p j)+s*(if p j=e then 1 else 0)) else 0:=by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h:p i=e <;> simp [h]
  simp only [smul_eq_mul] at hp
  rw [he] at hp
  exact hp.const_mul c

theorem marked_force_abs (k:ℕ) (p:Fin k→I) (c:ℝ) (x:I→ℝ) (e:I)(B:ℝ)
    (hB:1≤B)(hx:∀ i,|x i|≤B):
    |forceWord k p c x e|≤|c| *((k:ℝ)*B^k):=by
  unfold forceWord
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    _≤∑ i:Fin k,|if p i=e then ∏ j ∈ Finset.univ.erase i,x (p j) else 0|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑ _i:Fin k,B^k:=by
      apply Finset.sum_le_sum
      intro i _
      by_cases h:p i=e
      · rw [if_pos h,Finset.abs_prod]
        calc
          _≤∏ _j ∈ Finset.univ.erase i,B:=Finset.prod_le_prod (fun _ _=>abs_nonneg _) (fun j _=>hx (p j))
          _=B^(Finset.univ.erase i).card:=Finset.prod_const _
          _≤_:=pow_le_pow_right₀ hB (by simp)
      · rw [if_neg h,abs_zero]
        positivity
    _=_:=by simp [nsmul_eq_mul]

omit [DecidableEq I] in
theorem marked_word_abs (k:ℕ)(p:Fin k→I)(c:ℝ)(x:I→ℝ)(B:ℝ)(_hB:0≤B)(hx:∀ i,|x i|≤B):
    |markedWord k p c x|≤|c| *B^k:=by
  unfold markedWord
  rw [abs_mul,Finset.abs_prod]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    _≤∏ _i:Fin k,B:=Finset.prod_le_prod (fun _ _=>abs_nonneg _) (fun i _=>hx (p i))
    _=_:=by simp

theorem countable_force_exact (k:ℕ) (p:Λ→Fin k→I) (c:Λ→ℝ) (x:I→ℝ) (e:I)(B:ℝ)
    (hB:1≤B)(hx:∀ i,|x i|≤B-1)(hc:Summable (fun l=>|c l|)):
    HasDerivAt (fun t:ℝ=>∑' l,markedWord k (p l) (c l) (fun i=>x i+t*(if i=e then 1 else 0)))
      (∑' l,forceWord k (p l) (c l) x e) 0:=by
  let u:=fun l=>|c l| *((k:ℝ)*B^k)
  let g:=fun l (t:ℝ)=>markedWord k (p l) (c l) (fun i=>x i+t*(if i=e then 1 else 0))
  let g':=fun l (t:ℝ)=>forceWord k (p l) (c l) (fun i=>x i+t*(if i=e then 1 else 0)) e
  have h0:(0:ℝ)∈Ioo (-1:ℝ) 1:=by norm_num
  have hsum:Summable (fun l=>g l 0):=by
    apply Summable.of_norm_bounded (fun l=>|c l| *B^k) (hc.mul_right _)
    intro l
    simpa [g,Real.norm_eq_abs] using marked_word_abs k (p l) (c l) x B (by linarith) (fun i=>(hx i).trans (by linarith))
  have hR (l:Λ)(t:ℝ)(ht:t∈Ioo (-1:ℝ) 1):‖g' l t‖≤u l:=by
    unfold g' u
    rw [Real.norm_eq_abs]
    apply marked_force_abs k (p l) (c l) _ e B hB
    intro i
    have ht':|t|≤1:=abs_le.mpr ⟨ht.1.le,ht.2.le⟩
    calc
      _≤|x i|+|t*(if i=e then 1 else 0)|:=abs_add_le _ _
      _≤_:=by
        by_cases h:i=e
        · subst i
          simp
          linarith [hx e,ht']
        · simp [h]
          linarith [hx i]
  have H:=hasDerivAt_tsum_of_isPreconnected (u:=u) (g:=g) (g':=g')
      (hc.mul_right _) isOpen_Ioo isPreconnected_Ioo (fun l t _=>marked_force_at k (p l) (c l) x e t)
      hR h0 hsum h0
  simpa [g,g'] using H

end XuGap.ActualStationaryCountableScalarForce948
end
#print axioms XuGap.ActualStationaryCountableScalarForce948.marked_force_at
#print axioms XuGap.ActualStationaryCountableScalarForce948.marked_force_abs
#print axioms XuGap.ActualStationaryCountableScalarForce948.marked_word_abs
#print axioms XuGap.ActualStationaryCountableScalarForce948.countable_force_exact
