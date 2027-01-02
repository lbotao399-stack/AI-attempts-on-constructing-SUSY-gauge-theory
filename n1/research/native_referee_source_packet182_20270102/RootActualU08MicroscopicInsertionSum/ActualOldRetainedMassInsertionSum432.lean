import ActualOldRetainedFourWordMassInsertion432

noncomputable section
set_option maxHeartbeats 500000
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 Equiv Equiv.Perm
open scoped Matrix BigOperators

theorem actual_four_source_sum432 (r:ℕ)(A B:OMat ((r+2)*2))
    (f g:Fin ((r+2)*2)→ℂ)(π:Equiv.Perm (Fin ((r+2)*2))):
    (∑i:Fin ((r+2)*2),∑j:Fin ((r+2)*2),
      B i j*fourSourceTerm432 r A f g (massBasis432 i) (massBasis432 j) π)
      =retainedMarkedTerm432 r A B f g π 0:=by
  classical
  unfold retainedMarkedTerm432 fourSourceTerm432
  rw [product_erase_zero_succ]
  let a:=π (finProdFinEquiv ((1:Fin (r+2)),(0:Fin 2)))
  let b:=π (finProdFinEquiv ((1:Fin (r+2)),(1:Fin 2)))
  let C:=retainedPrefix432 r f g π
  let P:=∏j:Fin r,pairAt (r+2) A π j.succ.succ
  change (∑i,∑j,B i j*(C*massBasis432 i a*massBasis432 j b*P))=C*B a b*P
  have ha: (∑i,∑j,B i j*(C*massBasis432 i a*massBasis432 j b*P)) =
      ∑i,∑j,(if a=i then (if b=j then C*B i j*P else 0) else 0):=by
    apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _
    unfold massBasis432
    split <;> split <;> simp_all <;> ring
  rw [ha]
  simp [eq_comm]

theorem actual_ordered_two_mass_fourInsertion432 (r:ℕ)(A B:OMat ((r+2)*2))
    (f g:Fin ((r+2)*2)→ℂ):
    HasDerivAt (fun t:ℂ=>orderedWord ((r+2)*2) 2 (A+t • B) ![f,g])
      ((1/2:ℂ)*∑i:Fin ((r+2)*2),∑j:Fin ((r+2)*2),
       B i j*orderedWord ((r+2)*2) 4 A ![f,g,massBasis432 i,massBasis432 j]) 0:=by
  have hd:=actual_ordered_two_mass_mark432 r A B f g
  have he:(∑i:Fin ((r+2)*2),∑j:Fin ((r+2)*2),
       B i j*orderedWord ((r+2)*2) 4 A ![f,g,massBasis432 i,massBasis432 j])=
       (∑π:Equiv.Perm (Fin ((r+2)*2)),retainedMarkedTerm432 r A B f g π 0)/
       ((2:ℂ)^r*(Nat.factorial r:ℂ)):=by
    simp_rw [actual_ordered_four_firstPairs432,←mul_div_assoc,←Finset.sum_div]
    congr 1
    simp_rw [Finset.mul_sum]
    calc
      _ = ∑i:Fin ((r+2)*2),∑π:Equiv.Perm (Fin ((r+2)*2)),∑j:Fin ((r+2)*2),
          B i j*fourSourceTerm432 r A f g (massBasis432 i) (massBasis432 j) π := by
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_comm]
      _ = ∑π:Equiv.Perm (Fin ((r+2)*2)),∑i:Fin ((r+2)*2),∑j:Fin ((r+2)*2),
          B i j*fourSourceTerm432 r A f g (massBasis432 i) (massBasis432 j) π := by
        rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl;intro π _
        exact actual_four_source_sum432 r A B f g π
  rw [he]
  have hfac : (1/2:ℂ)*((∑π:Equiv.Perm (Fin ((r+2)*2)),retainedMarkedTerm432 r A B f g π 0)/
    ((2:ℂ)^r*(Nat.factorial r:ℂ))) =
    (∑π:Equiv.Perm (Fin ((r+2)*2)),retainedMarkedTerm432 r A B f g π 0)/
    (2*((2:ℂ)^r*(Nat.factorial r:ℂ))) := by rw [div_mul_eq_div_div]; ring
  rw [hfac]
  exact hd

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_four_source_sum432
#print axioms B7ActualOldOriginalObsGauge.actual_ordered_two_mass_fourInsertion432
