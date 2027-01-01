import B7ActualOldOrderedWordFullGaugeCongruence432

/-! Expand literal original ordered word along the actual source basis. -/
noncomputable section
namespace B7ActualOldOrderedWordGauge
open XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix BigOperators

def basisRows (N k:ℕ)(u:Fin k→Fin N):Fin k→Fin N→ℂ :=
  fun j i=>if i=u j then 1 else 0

theorem basis_source_product (N k:ℕ)(v:Fin k→Fin N)(f:Fin k→Fin N→ℂ):
    (∑ u:Fin k→Fin N,(∏ j:Fin k,f j (u j))*(∏ j:Fin k,basisRows N k u j (v j))) =
      ∏ j:Fin k,f j (v j):=by
  classical
  simp only [←Finset.prod_mul_distrib,basisRows]
  rw [←Fintype.prod_sum (fun j:Fin k=>fun a:Fin N=>f j a*(if v j=a then (1:ℂ) else 0))]
  apply Finset.prod_congr rfl
  intro j hj
  simp [mul_ite]

theorem actual_orderedWord_expand_source_basis (N k:ℕ)
    (A:Matrix (Fin N) (Fin N) ℂ)(f:Fin k→Fin N→ℂ):
    orderedWord N k A f=
      ∑ u:Fin k→Fin N,(∏ j:Fin k,f j (u j))*orderedWord N k A (basisRows N k u):=by
  classical
  by_cases hN:N=0
  · subst N
    by_cases hk:k=0
    · subst k
      simp [orderedWord]
    · simp [orderedWord,hk]
  · by_cases hgood:k≤N ∧ (N-k)%2=0
    · simp only [orderedWord,dif_neg hN,if_pos hgood,mul_assoc]
      simp_rw [←mul_div_assoc,←Finset.sum_div]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro π hpπ
      let v:Fin k→Fin N:=fun j=>π ⟨j.val%N,Nat.mod_lt _ (Nat.pos_of_ne_zero hN)⟩
      let Q:ℂ:=∏j:Fin ((N-k)/2),A (π ⟨(k+2*j.val)%N,Nat.mod_lt _ (Nat.pos_of_ne_zero hN)⟩)
        (π ⟨(k+2*j.val+1)%N,Nat.mod_lt _ (Nat.pos_of_ne_zero hN)⟩)
      let s:ℂ:=((Equiv.Perm.sign π:ℤ):ℂ)
      change s*((∏j:Fin k,f j (v j))*Q)=
        ∑u:Fin k→Fin N,(∏j:Fin k,f j (u j))*(s*((∏j:Fin k,basisRows N k u j (v j))*Q))
      calc
        _ = s*(∑u:Fin k→Fin N,(∏j:Fin k,f j (u j))*
          (∏j:Fin k,basisRows N k u j (v j)))*Q := by rw [basis_source_product]; ring
        _ = _ := by
          rw [Finset.mul_sum,Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro u hu
          ring
    · simp [orderedWord,hN,hgood]

end B7ActualOldOrderedWordGauge
#print axioms B7ActualOldOrderedWordGauge.actual_orderedWord_expand_source_basis
