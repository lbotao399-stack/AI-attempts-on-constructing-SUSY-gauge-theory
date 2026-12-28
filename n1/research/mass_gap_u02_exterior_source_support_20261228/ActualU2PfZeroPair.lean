import XuGap.ActualU2PfaffianCongruence
namespace XuGap.ActualU2PfZeroPair
noncomputable section
open scoped Matrix BigOperators
open Equiv Equiv.Perm ActualFiniteSU2OverlapU01 ActualU2PfaffianCongruence
theorem pf_zero_row_col (r:ℕ) (A:Matrix (Fin (r*2)) (Fin (r*2)) ℂ)
    (i:Fin (r*2)) (hr:∀ j,A i j=0) (hc:∀ j,A j i=0) :
    pfaffianOrdered (r*2) A=0 := by
  rw [actual_pf_alternating,pairedAlternating_apply]
  simp only [Pi.basisFun_apply,Matrix.toBilin'_single]
  have hz : (∑ π:Equiv.Perm (Fin (r*2)), ((sign π:ℤ):ℂ)* ∏ j:Fin r,
      A (π (finProdFinEquiv (j,0))) (π (finProdFinEquiv (j,1))))=0 := by
    apply Finset.sum_eq_zero
    intro π _
    obtain ⟨u,hu⟩:=π.surjective i
    obtain ⟨⟨j,k⟩,hk⟩:=(finProdFinEquiv (m:=r) (n:=2)).surjective u
    have hzk : A (π (finProdFinEquiv (j,0))) (π (finProdFinEquiv (j,1)))=0 := by
      fin_cases k
      · change finProdFinEquiv (j,(0:Fin 2))=u at hk
        rw [hk,hu,hr]
      · change finProdFinEquiv (j,(1:Fin 2))=u at hk
        rw [hk,hu,hc]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hzk,mul_zero]
  rw [hz,mul_zero]
#print axioms pf_zero_row_col
end
end XuGap.ActualU2PfZeroPair
