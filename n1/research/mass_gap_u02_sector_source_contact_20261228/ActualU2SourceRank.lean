import XuGap.ActualU2OrderedSourceCongruence
namespace XuGap.ActualU2SourceRank
noncomputable section
open scoped Matrix BigOperators
open ActualFiniteSU2OverlapU01 ActualU2OrderedSourceCongruence

theorem source_word_invalid (N k:ℕ) (A:Matrix (Fin N) (Fin N) ℂ)
    (f:Fin k→Fin N→ℂ) (h:¬(k≤N ∧ (N-k)%2=0)) :
    orderedWord N k A f=0 := by
  by_cases hN:N=0
  · subst N
    have hk:k≠0 := by intro hh; subst k; exact h (by simp)
    simp [orderedWord,hk]
  · simp [orderedWord,hN,h]
theorem orderedWord_all_rank_congr (N k:ℕ) (A T:Matrix (Fin N) (Fin N) ℂ)
    (f:Fin k→Fin N→ℂ) :
    orderedWord N k (Tᵀ*A*T) (fun j=>f j ᵥ* T)=T.det*orderedWord N k A f := by
  by_cases h:k≤N ∧ (N-k)%2=0
  · obtain ⟨r,hr⟩ : ∃ r:ℕ,N=k+r*2 := ⟨(N-k)/2,by omega⟩
    subst N
    exact actual_orderedWord_congr k r A T f
  · rw [source_word_invalid N k _ _ h,source_word_invalid N k _ _ h,mul_zero]
theorem full_saturation_determinant (N:ℕ) (A f:Matrix (Fin N) (Fin N) ℂ) :
    orderedWord N N A f=f.det := by
  change orderedWord (N+0*2) N A f=_
  rw [orderedWord_alternating N 0 A f,wordAlternating_apply]
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one,inv_one,one_mul,Fin.prod_univ_zero,Pi.basisFun_apply,rowLin_single]
  rw [←Matrix.det_transpose f,Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro π _
  apply congrArg (fun z => ((Equiv.Perm.sign π:ℤ):ℂ)*z)
  apply Finset.prod_congr rfl
  intro j _
  simp only [Matrix.transpose_apply]
  congr 2
#print axioms source_word_invalid
#print axioms orderedWord_all_rank_congr
#print axioms full_saturation_determinant
end
end XuGap.ActualU2SourceRank
