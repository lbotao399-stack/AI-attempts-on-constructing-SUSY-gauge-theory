import ActualHistoryEvenMetric432

/-! Actual hypercubic signed coordinate reindex of true ordinary
box/filter and alias pairs. Odd centered aliases are transformed
by an exact permutation, not nearest momentum. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators

abbrev ActualHistorySignedCoordinate432:=Equiv.Perm (Fin 4)×(Fin 4→Bool)

def actualHistorySignedMomentum432 (h:ActualHistorySignedCoordinate432)
    (p:HistMomentum):HistMomentum:=
  fun i=>if h.2 i then p (h.1 i) else -(p (h.1 i))

def actualHistorySignedInverse432 (h:ActualHistorySignedCoordinate432):ActualHistorySignedCoordinate432:=
  (h.1.symm,fun j=>h.2 (h.1.symm j))

theorem actualHistorySignedMomentumNeg432 (h:ActualHistorySignedCoordinate432)(p:HistMomentum):
    actualHistorySignedMomentum432 h (-p)= -actualHistorySignedMomentum432 h p:=by
  funext i
  unfold actualHistorySignedMomentum432
  split <;> simp

theorem actualHistorySignedScale432 (h:ActualHistorySignedCoordinate432)(L:ℕ)(p:HistMomentum):
    histScale L (actualHistorySignedMomentum432 h p)=actualHistorySignedMomentum432 h (histScale L p):=by
  funext i
  unfold actualHistorySignedMomentum432 histScale
  split <;> simp

theorem actualHistorySignedQPair432 (h:ActualHistorySignedCoordinate432)(p:HistMomentum)(i:Fin 4):
    histQ (actualHistorySignedMomentum432 h p) i*histQstar (actualHistorySignedMomentum432 h p) i=
      histQ p (h.1 i)*histQstar p (h.1 i):=by
  unfold histQ histQstar actualHistorySignedMomentum432
  by_cases hi:h.2 i <;> simp [hi] <;> ring

theorem actualHistorySignedDelta432 (h:ActualHistorySignedCoordinate432)(p:HistMomentum):
    histDelta (actualHistorySignedMomentum432 h p)=histDelta p:=by
  unfold histDelta
  simp_rw [actualHistorySignedQPair432]
  exact h.1.sum_comp _

theorem actualHistorySignedLinePair432 (h:ActualHistorySignedCoordinate432)(L:ℕ)(p:HistMomentum)(i:Fin 4):
    histLine L (actualHistorySignedMomentum432 h p) i*
      histLine L (-actualHistorySignedMomentum432 h p) i=
    histLine L p (h.1 i)*histLine L (-p) (h.1 i):=by
  unfold histLine actualHistorySignedMomentum432
  by_cases hi:h.2 i <;> simp [hi] <;> ring

def actualHistorySlotReverse432 (L:ℕ):Equiv.Perm (Fin L) where
  toFun a:=⟨L-1-a.val,by have h:=a.isLt;omega⟩
  invFun a:=⟨L-1-a.val,by have h:=a.isLt;omega⟩
  left_inv a:=by apply Fin.ext; dsimp; have h:=a.isLt;omega
  right_inv a:=by apply Fin.ext; dsimp; have h:=a.isLt;omega

theorem actualHistorySlotReverseCenter432 (L:ℕ)(hodd:L%2=1)(a:Fin L):
    (((actualHistorySlotReverse432 L a).val:ℤ)-(((L-1)/2:ℕ):ℤ))=
      -((a.val:ℤ)-(((L-1)/2:ℕ):ℤ)):=by
  unfold actualHistorySlotReverse432
  dsimp
  have h:=a.isLt
  omega

theorem actualHistoryOrdinaryBoxSlotEven432 (L:ℕ)(hodd:L%2=1)(z:ℂ):
    (∑a:Fin L,Complex.exp (Complex.I*((a.val:ℂ)-(((L-1)/2:ℕ):ℂ))*(-z)))=
      ∑a:Fin L,Complex.exp (Complex.I*((a.val:ℂ)-(((L-1)/2:ℕ):ℂ))*z):=by
  rw [←(actualHistorySlotReverse432 L).sum_comp
    (fun a:Fin L=>Complex.exp (Complex.I*((a.val:ℂ)-(((L-1)/2:ℕ):ℂ))*(-z)))]
  apply Finset.sum_congr rfl
  intro a _
  have h:=actualHistorySlotReverseCenter432 L hodd a
  have hC:((actualHistorySlotReverse432 L a).val:ℂ)-(((L-1)/2:ℕ):ℂ)=
      -((a.val:ℂ)-(((L-1)/2:ℕ):ℂ)):=by exact_mod_cast h
  rw [hC]
  congr 1
  ring

theorem actualHistorySignedBox432 (h:ActualHistorySignedCoordinate432)(L:ℕ)(hodd:L%2=1)(p:HistMomentum):
    histBox L (actualHistorySignedMomentum432 h p)=histBox L p:=by
  unfold histBox
  trans ∏i:Fin 4,(∑a:Fin L,Complex.exp
    (Complex.I*((a.val:ℂ)-(((L-1)/2:ℕ):ℂ))*p (h.1 i)))/(L:ℂ)
  · apply Finset.prod_congr rfl
    intro i _
    unfold actualHistorySignedMomentum432
    by_cases hi:h.2 i
    · simp [hi]
    · simp only [hi,if_false]
      rw [actualHistoryOrdinaryBoxSlotEven432 L hodd]
  · exact h.1.prod_comp _

theorem actualHistorySignedFilterPair432 (h:ActualHistorySignedCoordinate432)(L J:ℕ)(hodd:L%2=1)
    (p:HistMomentum)(i:Fin 4):
    histFilter L J (actualHistorySignedMomentum432 h p) i*
      histFilterStar L J (actualHistorySignedMomentum432 h p) i=
    histFilter L J p (h.1 i)*histFilterStar L J p (h.1 i):=by
  unfold histFilterStar histFilter
  rw [actualHistorySignedBox432 h L hodd p,←actualHistorySignedMomentumNeg432,
    actualHistorySignedBox432 h L hodd (-p)]
  have hL:=actualHistorySignedLinePair432 h L p i
  linear_combination ((histBox L p)^J*(histBox L (-p))^J)*hL

def actualHistorySignedAlias432 (h:ActualHistorySignedCoordinate432)(L:ℕ):Equiv.Perm (HistAlias L) where
  toFun l i:=if h.2 i then l (h.1 i) else actualHistorySlotReverse432 L (l (h.1 i))
  invFun l j:=if h.2 (h.1.symm j) then l (h.1.symm j)
    else actualHistorySlotReverse432 L (l (h.1.symm j))
  left_inv l:=by
    funext j
    dsimp
    by_cases hi:h.2 (h.1.symm j) <;> simp [hi,Equiv.apply_symm_apply] <;>
      exact (actualHistorySlotReverse432 L).left_inv _
  right_inv l:=by
    funext i
    dsimp
    by_cases hi:h.2 i <;> simp [hi,Equiv.symm_apply_apply] <;>
      exact (actualHistorySlotReverse432 L).right_inv _

theorem actualHistorySignedAliasPrincipal432 (h:ActualHistorySignedCoordinate432)(L:ℕ)
    (hL:0<L)(hodd:L%2=1):
    actualHistorySignedAlias432 h L (histPrincipalAlias L hL)=histPrincipalAlias L hL:=by
  funext i
  unfold actualHistorySignedAlias432
  dsimp
  by_cases hi:h.2 i
  · simp [hi,histPrincipalAlias]
  · simp only [hi,if_false]
    apply Fin.ext
    dsimp [actualHistorySlotReverse432,histPrincipalAlias]
    omega

theorem actualHistorySignedAliasMomentum432 (h:ActualHistorySignedCoordinate432)(L:ℕ)
    (hodd:L%2=1)(p:HistMomentum)(l:HistAlias L):
    histAliasMomentum L (actualHistorySignedMomentum432 h p)
      (actualHistorySignedAlias432 h L l)=
      actualHistorySignedMomentum432 h (histAliasMomentum L p l):=by
  funext i
  unfold histAliasMomentum actualHistorySignedMomentum432 actualHistorySignedAlias432
  dsimp
  by_cases hi:h.2 i
  · simp [hi]
  · simp only [hi,if_false]
    have hR:=actualHistorySlotReverseCenter432 L hodd (l (h.1 i))
    have hC:((actualHistorySlotReverse432 L (l (h.1 i))).val:ℂ)-(((L-1)/2:ℕ):ℂ)=
        -(((l (h.1 i)).val:ℂ)-(((L-1)/2:ℕ):ℂ)):=by exact_mod_cast hR
    rw [hC]
    ring

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistorySignedFilterPair432
#print axioms Step17Source.Occupied.HardTwo.actualHistorySignedAliasMomentum432
