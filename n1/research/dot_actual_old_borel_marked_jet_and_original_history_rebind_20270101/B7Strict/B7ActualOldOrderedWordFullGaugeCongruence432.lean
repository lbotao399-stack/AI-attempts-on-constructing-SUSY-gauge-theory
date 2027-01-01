import B7ActualOldOrderedWordGaugeActualProduct432

/-! Original full ordered Word determinant congruence. No skew/inverse/Pf
division premise; same true actual numerical source vector transport. -/
noncomputable section
namespace B7ActualOldOrderedWordGauge
open XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix BigOperators

theorem actualPosition_alternating_congr (N k r:ℕ)(h:k+2*r=N)
    (G A:Matrix (Fin N) (Fin N) ℂ)(f:Fin k→Fin N→ℂ):
    (∑π:Equiv.Perm (Fin N),((Equiv.Perm.sign π:ℤ):ℂ)*
      actualPositionWeight N k r h (G*A*Gᵀ) (fun j=>G*ᵥ f j) π)=
      G.det*(∑π:Equiv.Perm (Fin N),((Equiv.Perm.sign π:ℤ):ℂ)*
        actualPositionWeight N k r h A f π):=by
  classical
  simp_rw [actualPositionWeight_expand N k r h G A f,Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑b:Fin N→Fin N,(selectedColumns G b).det*actualPositionWeight N k r h A f b:=by
      apply Finset.sum_congr rfl
      intro b hb
      rw [Matrix.det_apply',Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro π hπ
      simp [selectedColumns,Matrix.submatrix_apply,mul_assoc]
    _ = _ :=by simpa only [Finset.mul_sum] using selectedColumns_weighted_sum G (actualPositionWeight N k r h A f)

theorem actual_orderedWord_congr (N k:ℕ)(G A:Matrix (Fin N) (Fin N) ℂ)(f:Fin k→Fin N→ℂ):
    orderedWord N k (G*A*Gᵀ) (fun j=>G*ᵥ f j)=G.det*orderedWord N k A f:=by
  classical
  by_cases hN:N=0
  · subst N
    simp [orderedWord]
  · by_cases hgood:k≤N ∧ (N-k)%2=0
    · let r:ℕ:=(N-k)/2
      have h:k+2*r=N:=by dsimp [r];omega
      have hp (B:Matrix (Fin N) (Fin N) ℂ)(v:Fin k→Fin N→ℂ)(π:Equiv.Perm (Fin N)):
          (∏j:Fin k,v j (π ⟨j.val%N,Nat.mod_lt _ (Nat.pos_of_ne_zero hN)⟩))*
          (∏j:Fin r,B (π ⟨(k+2*j.val)%N,Nat.mod_lt _ (Nat.pos_of_ne_zero hN)⟩)
            (π ⟨(k+2*j.val+1)%N,Nat.mod_lt _ (Nat.pos_of_ne_zero hN)⟩))=
          actualPositionWeight N k r h B v π:=by
        unfold actualPositionWeight
        simp only [position_source N k r h hN,position_pair N k r h hN]
        simp
      simp only [orderedWord,dif_neg hN,if_pos hgood,mul_assoc]
      rw [←mul_assoc G A Gᵀ]
      change (∑π:Equiv.Perm (Fin N),((Equiv.Perm.sign π:ℤ):ℂ)*
        ((∏j:Fin k,(G*ᵥ f j) (π ⟨j.val%N,Nat.mod_lt _ (Nat.pos_of_ne_zero hN)⟩))*
        (∏j:Fin r,(G*A*Gᵀ) (π ⟨(k+2*j.val)%N,Nat.mod_lt _ (Nat.pos_of_ne_zero hN)⟩)
          (π ⟨(k+2*j.val+1)%N,Nat.mod_lt _ (Nat.pos_of_ne_zero hN)⟩))))/
          ((2:ℂ)^r*(Nat.factorial r:ℂ))=
        G.det*((∑π:Equiv.Perm (Fin N),((Equiv.Perm.sign π:ℤ):ℂ)*
          ((∏j:Fin k,f j (π ⟨j.val%N,Nat.mod_lt _ (Nat.pos_of_ne_zero hN)⟩))*
          (∏j:Fin r,A (π ⟨(k+2*j.val)%N,Nat.mod_lt _ (Nat.pos_of_ne_zero hN)⟩)
            (π ⟨(k+2*j.val+1)%N,Nat.mod_lt _ (Nat.pos_of_ne_zero hN)⟩))))/
          ((2:ℂ)^r*(Nat.factorial r:ℂ)))
      simp_rw [hp]
      rw [actualPosition_alternating_congr N k r h G A f,mul_div_assoc]
    · simp [orderedWord,hN,hgood]

end B7ActualOldOrderedWordGauge
#print axioms B7ActualOldOrderedWordGauge.actual_orderedWord_congr
