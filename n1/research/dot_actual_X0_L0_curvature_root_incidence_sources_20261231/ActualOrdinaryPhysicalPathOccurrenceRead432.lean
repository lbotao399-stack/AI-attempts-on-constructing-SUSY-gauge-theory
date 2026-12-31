import ActualOrdinaryPhysicalX0MeanColumnCount432

/-! Exact arbitrary physical field read on the actual signed
axial path, as the same numbered predecessor occurrence bank
used by the positive row/column root counts. No plane-wave-only
identity and no nearest physical route substitute. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
variable {N:ℕ+}

theorem actualPhysicalLiftAdd432 (x:Paper.Lattice N)(a b:LiftVector):
    actualOrdinaryPeriodicLift (actualOrdinaryPeriodicLift x a) b=
      actualOrdinaryPeriodicLift x (a+b):=by
  funext i
  simp [actualOrdinaryPeriodicLift,Pi.add_apply,Int.cast_add,add_assoc]

theorem actualPhysicalLiftSinglePositive432 (x:Paper.Lattice N)(i:Fin 4):
    actualOrdinaryPeriodicLift x (Pi.single i (1:ℤ))=x+Paper.unitStep i:=by
  funext j
  by_cases h:j=i <;> simp [actualOrdinaryPeriodicLift,Paper.unitStep,Pi.single_apply,h,Pi.add_apply]

theorem actualPhysicalLiftSingleNegative432 (x:Paper.Lattice N)(i:Fin 4):
    actualOrdinaryPeriodicLift x (Pi.single i (-1:ℤ))=x-Paper.unitStep i:=by
  funext j
  by_cases h:j=i <;> simp [actualOrdinaryPeriodicLift,Paper.unitStep,Pi.single_apply,h,Pi.sub_apply,sub_eq_add_neg]

theorem actualComplexPhysicalPathReadAppend432 (A:actualPhysicalComplexPotential432 N)
    (c:Fin 3)(x:Paper.Lattice N)(p q:List Step):
    actualComplexPhysicalPathRead432 A c x (p++q)=
      actualComplexPhysicalPathRead432 A c x p+
      actualComplexPhysicalPathRead432 A c (actualOccupiedPaperRouteEnd x p) q:=by
  induction p generalizing x with
  | nil=>simp [actualComplexPhysicalPathRead432,actualOccupiedPaperRouteEnd]
  | cons s p ih=>simp [actualComplexPhysicalPathRead432,actualOccupiedPaperRouteEnd,ih,add_assoc]

theorem actualComplexPositiveAxisRead432 (A:actualPhysicalComplexPotential432 N)
    (c:Fin 3)(x:Paper.Lattice N)(i:Fin 4)(n:ℕ):
    actualComplexPhysicalPathRead432 A c x (List.replicate n (.inl i))=
      ∑k∈Finset.range n,A ((actualOrdinaryPeriodicLift x (Pi.single i (k:ℤ)),i),c):=by
  induction n generalizing x with
  | zero=>simp [actualComplexPhysicalPathRead432]
  | succ n ih=>
    rw [List.replicate_succ,actualComplexPhysicalPathRead432,ih,Finset.sum_range_succ']
    simp only [actualComplexPhysicalStepRead432,actualOccupiedPaperEnd]
    have h0:actualOrdinaryPeriodicLift x (Pi.single i (0:ℤ))=x:=by
      funext j; simp [actualOrdinaryPeriodicLift]
    rw [h0]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [←actualPhysicalLiftSinglePositive432,actualPhysicalLiftAdd432]
    congr 3
    funext j
    by_cases h:j=i <;> simp [Pi.single_apply,h,add_comm]

theorem actualComplexNegativeAxisRead432 (A:actualPhysicalComplexPotential432 N)
    (c:Fin 3)(x:Paper.Lattice N)(i:Fin 4)(n:ℕ):
    actualComplexPhysicalPathRead432 A c x (List.replicate n (.inr i))=
      ∑k∈Finset.range n,-A ((actualOrdinaryPeriodicLift x (Pi.single i (-((k:ℤ)+1))),i),c):=by
  induction n generalizing x with
  | zero=>simp [actualComplexPhysicalPathRead432]
  | succ n ih=>
    rw [List.replicate_succ,actualComplexPhysicalPathRead432,ih,Finset.sum_range_succ']
    simp only [actualComplexPhysicalStepRead432,actualOccupiedPaperEnd]
    rw [←actualPhysicalLiftSingleNegative432]
    simp only [Nat.cast_zero,zero_add,neg_one]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [actualPhysicalLiftAdd432]
    congr 4
    funext j
    by_cases h:j=i <;> simp [Pi.single_apply,h] <;> ring

theorem actualComplexAxisRead432 (A:actualPhysicalComplexPotential432 N)
    (c:Fin 3)(x:Paper.Lattice N)(i:Fin 4)(z:ℤ):
    actualComplexPhysicalPathRead432 A c x (axisRoute i z)=
      if z<0 then ∑k:Fin z.natAbs,-A ((actualOrdinaryPeriodicLift x (Pi.single i (-((k.val:ℤ)+1))),i),c)
      else ∑k:Fin z.natAbs,A ((actualOrdinaryPeriodicLift x (Pi.single i (k.val:ℤ)),i),c):=by
  unfold axisRoute
  by_cases h:z<0
  · simp only [h,if_true]
    rw [actualComplexNegativeAxisRead432,Fin.sum_univ_eq_sum_range]
  · simp only [h,if_false]
    rw [actualComplexPositiveAxisRead432,Fin.sum_univ_eq_sum_range]

theorem actualPhysicalAxisEnd432 (x:Paper.Lattice N)(i:Fin 4)(z:ℤ):
    actualOccupiedPaperRouteEnd x (axisRoute i z)=actualOrdinaryPeriodicLift x (Pi.single i z):=by
  have hPos(n:ℕ)(y:Paper.Lattice N):
      actualOccupiedPaperRouteEnd y (List.replicate n (.inl i))=
        actualOrdinaryPeriodicLift y (Pi.single i (n:ℤ)):=by
    induction n generalizing y with
    | zero=>funext j;simp [actualOccupiedPaperRouteEnd,actualOrdinaryPeriodicLift]
    | succ n ih=>
      rw [List.replicate_succ,actualOccupiedPaperRouteEnd,ih]
      simp only [actualOccupiedPaperEnd]
      rw [←actualPhysicalLiftSinglePositive432,actualPhysicalLiftAdd432]
      congr 1
      funext j
      by_cases h:j=i <;> simp [Pi.single_apply,h] <;> ring
  have hNeg(n:ℕ)(y:Paper.Lattice N):
      actualOccupiedPaperRouteEnd y (List.replicate n (.inr i))=
        actualOrdinaryPeriodicLift y (Pi.single i (-(n:ℤ))) :=by
    induction n generalizing y with
    | zero=>funext j;simp [actualOccupiedPaperRouteEnd,actualOrdinaryPeriodicLift]
    | succ n ih=>
      rw [List.replicate_succ,actualOccupiedPaperRouteEnd,ih]
      simp only [actualOccupiedPaperEnd]
      rw [←actualPhysicalLiftSingleNegative432,actualPhysicalLiftAdd432]
      congr 1
      funext j
      by_cases h:j=i <;> simp [Pi.single_apply,h] <;> ring
  unfold axisRoute
  by_cases h:z<0
  · simp only [h,if_true,hNeg]
    have he:-(z.natAbs:ℤ)=z:=by omega
    rw [he]
  · simp only [h,if_false,hPos]
    have he:(z.natAbs:ℤ)=z:=by omega
    rw [he]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualComplexAxisRead432
