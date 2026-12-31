import ActualOldHistoryCurrentColumnResidueFiber432
import ActualOldHistoryFreeEndEndpointGeometry432

/-! Actual full ordered current-column route lift/count, and
same literal physical endpoint condition in terms of the true
lift. Path order remains a genuine label even when endpoint
coincides. Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
noncomputable section
variable {N:ℕ+}

theorem actualOldOrderedRouteNet432(z:LiftVector)(π:Equiv.Perm (Fin 4))(j:Fin 4):
    signedNet (actualOccupiedOrderedRoute z π) j=z j:=by
  have he:∑i:Fin 4,(if π i=j then z (π i) else 0) = z j:=by
    rw [Equiv.sum_comp π]
    simp
  simpa [actualOccupiedOrderedRoute,signedNet_append,axisRoute_net,Fin.sum_univ_four,add_assoc] using he

theorem actualOldOrderedRouteLength432(z:LiftVector)(π:Equiv.Perm (Fin 4)):
    (actualOccupiedOrderedRoute z π).length=∑i,(z i).natAbs:=by
  have he:∑i:Fin 4,(z (π i)).natAbs=∑i:Fin 4,(z i).natAbs:=Equiv.sum_comp π _
  simpa [actualOccupiedOrderedRoute,axisRoute,Fin.sum_univ_four,add_assoc] using he

theorem actualOldPaperRouteEndLift432(x:Paper.Lattice N)(p:List Step)(j:Fin 4):
    actualOccupiedPaperRouteEnd x p j=x j+(signedNet p j:ZMod N.val):=by
  induction p generalizing x with
  | nil=>simp [actualOccupiedPaperRouteEnd,signedNet]
  | cons s q ih=>
    rw [actualOccupiedPaperRouteEnd,ih]
    cases s with
    | inl i=>
      simp only [actualOccupiedPaperEnd,Pi.add_apply,Paper.unitStep]
      unfold signedNet
      simp only [List.count_cons,beq_iff_eq,Sum.inl.injEq,Sum.inl_ne_inr,if_false,
        Nat.cast_add,Int.cast_sub,Int.cast_add]
      by_cases hij:i=j <;> simp [hij] <;> abel
    | inr i=>
      simp only [actualOccupiedPaperEnd,Pi.sub_apply,Paper.unitStep]
      unfold signedNet
      simp only [List.count_cons,beq_iff_eq,Sum.inr.injEq,Sum.inr_ne_inl,if_false,
        Nat.cast_add,Int.cast_sub,Int.cast_add]
      by_cases hij:i=j <;> simp [hij] <;> abel

theorem actualOldCurrentColumnEndLift432(L m:ℕ)(x:Paper.Lattice N)
    (p:ActualFirstVariablePathChoice L m)(j:Fin 4):
    actualOccupiedPaperRouteEnd x (actualFirstVariableRoute L m p) j=
      x j+(actualFirstVariableOffset L m p.1 j:ZMod N.val):=by
  rw [actualOldPaperRouteEndLift432,actualFirstVariableRoute,actualOldOrderedRouteNet432]

theorem actualOldColumnOffsetLengthBound432(L m:ℕ)(p:ActualFirstVariablePathChoice L m):
    (actualFirstVariableRoute L m p).length≤2*m*L:=by
  rw [actualFirstVariableRoute,actualOldOrderedRouteLength432]
  calc
    _≤∑i:Fin 4,∑j:Fin m,(((p.1 j i).val:ℤ)-(((L-1)/2:ℕ):ℤ)).natAbs:=by
      apply Finset.sum_le_sum
      intro i _
      unfold actualFirstVariableOffset
      exact Int.natAbs_sum_le _
    _≤∑i:Fin 4,∑j:Fin m,L/2:=by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      have h:(p.1 j i).val<L:=(p.1 j i).isLt
      omega
    _≤_:=by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      calc
        4*(m*(L/2))=m*(4*(L/2)):=by ring
        _≤m*(2*L):=Nat.mul_le_mul_left m (by omega)
        _=2*m*L:=by ring

end
end Step17Source.Occupied.Marked
