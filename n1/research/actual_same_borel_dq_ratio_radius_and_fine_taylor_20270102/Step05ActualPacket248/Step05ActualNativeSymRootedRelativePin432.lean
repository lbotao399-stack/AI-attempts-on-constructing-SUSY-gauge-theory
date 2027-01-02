import Step05ActualNativeRootedTensorPolarization432
import Step05ActualNativePinnedRootWeight432
import Step05ActualNativeTensorPinnedSubstitution432

/-! Numbered rooted physical scalar polarization is the complete
permutation average of the same tensor. Pinning one physical slot
converts its true root weight to the relative weight with exactly
k+1 decay reserve; permutation count k! cancels the normalization,
including repeated slots. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators
variable {R J X:Type}[Fintype R][Fintype J][DecidableEq J][PseudoMetricSpace X]
variable {k:ℕ}

def rawTopNativeSymRootedCoefficient432(T:R→(Fin k→J)→ℝ)(p:Fin k→J):ℝ:=
  (∑σ:Equiv.Perm (Fin k),∑r:R,T r (p∘σ))/(k.factorial:ℝ)

def rawTopNativeRelativeTensorWeight432(j0:J→X)(ρ:ℝ)(s:Fin k)(p:Fin k→J):ℝ:=
  ∏t:Fin k,Real.exp (ρ*dist (j0 (p s)) (j0 (p t)))

theorem rawTopNativeSymRootedRelativePin432(r0:R→X)(j0:J→X)(ρ:ℝ)(hρ:0≤ρ)
    (T:R→(Fin k→J)→ℝ)(B:ℝ)
    (hPin:∀s:Fin k,∀a:J,rawTopNativePinnedTensorMass432 r0 j0 (((k:ℝ)+1)*ρ) T s a≤B)
    (s:Fin k)(a:J):
    (∑p:Fin k→J,if p s=a then |rawTopNativeSymRootedCoefficient432 T p| *
      rawTopNativeRelativeTensorWeight432 j0 ρ s p else 0)≤B:=by
  classical
  let w:=rawTopNativeRelativeTensorWeight432 j0 ρ s
  let W:=rawTopNativeTensorRootWeight432 r0 j0 (((k:ℝ)+1)*ρ) T
  let C:ℝ:=(k.factorial:ℝ)⁻¹
  have hC:0≤C:=by unfold C; positivity
  have hTerm(σ:Equiv.Perm (Fin k))(r:R)(p:Fin k→J):|T r (p∘σ)| *w p≤W r (p∘σ):=by
    have hh:=rawTopNativePinnedRootWeight432 (fun t=>j0 ((p∘σ) t)) (r0 r) (σ.symm s) ρ hρ
    have hS:(p∘σ) (σ.symm s)=p s:=by simp [Function.comp_def]
    rw [hS] at hh
    have hW:w p=∏t:Fin k,Real.exp (ρ*dist (j0 (p s)) (j0 ((p∘σ) t))):=by
      unfold w rawTopNativeRelativeTensorWeight432
      exact (Fintype.prod_equiv σ _ _ (fun _=>rfl)).symm
    rw [hW]
    exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)
  have hReindex(σ:Equiv.Perm (Fin k))(r:R):
      (∑p:Fin k→J,if p s=a then W r (p∘σ) else 0)=
      ∑q:Fin k→J,if q (σ.symm s)=a then W r q else 0:=by
    let E:(Fin k→J)≃(Fin k→J):={
      toFun p:=p∘σ
      invFun q:=q∘σ.symm
      left_inv p:=by funext t;simp [Function.comp_def]
      right_inv p:=by funext t;simp [Function.comp_def]}
    apply Fintype.sum_equiv E
    intro p
    have he:(E p) (σ.symm s)=p s:=by simp [E,Function.comp_def]
    simp only [he]
    rfl
  unfold rawTopNativeSymRootedCoefficient432
  calc
    _≤∑p:Fin k→J,C*(if p s=a then ∑σ:Equiv.Perm (Fin k),∑r:R,W r (p∘σ) else 0):=by
      apply Finset.sum_le_sum
      intro p _
      by_cases hp:p s=a
      · rw [if_pos hp,if_pos hp,abs_div,abs_of_nonneg (by positivity:(0:ℝ)≤k.factorial)]
        rw [div_eq_inv_mul,mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hC
        calc
          _≤(∑σ:Equiv.Perm (Fin k),|∑r:R,T r (p∘σ)|)*w p:=
            mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs ..) (by unfold w rawTopNativeRelativeTensorWeight432;positivity)
          _≤∑σ:Equiv.Perm (Fin k),∑r:R,|T r (p∘σ)| *w p:=by
            rw [Finset.sum_mul]
            apply Finset.sum_le_sum;intro σ _
            rw [←Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs ..) (by unfold w rawTopNativeRelativeTensorWeight432;positivity)
          _≤_:=Finset.sum_le_sum (fun σ _=>Finset.sum_le_sum (fun r _=>hTerm σ r p))
      · simp [hp]
    _=C*(∑σ:Equiv.Perm (Fin k),∑r:R,∑p:Fin k→J,if p s=a then W r (p∘σ) else 0):=by
      rw [←Finset.mul_sum]
      apply congrArg (fun z:ℝ=>C*z)
      have he(p:Fin k→J):(if p s=a then ∑σ:Equiv.Perm (Fin k),∑r:R,W r (p∘σ) else 0)=
        ∑σ:Equiv.Perm (Fin k),∑r:R,if p s=a then W r (p∘σ) else 0:=by
        by_cases h:p s=a <;> simp [h]
      simp_rw [he]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl;intro σ _
      exact Finset.sum_comm
    _≤C*(∑σ:Equiv.Perm (Fin k),B):=by
      apply mul_le_mul_of_nonneg_left _ hC
      apply Finset.sum_le_sum
      intro σ _
      simp_rw [hReindex σ]
      exact hPin (σ.symm s) a
    _=B:=by
      rw [Finset.sum_const,nsmul_eq_mul]
      change C*((Fintype.card (Equiv.Perm (Fin k)):ℝ)*B)=B
      rw [Fintype.card_perm,Fintype.card_fin]
      unfold C
      have hk:(0:ℝ)<k.factorial:=by positivity
      field_simp
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeSymRootedRelativePin432
