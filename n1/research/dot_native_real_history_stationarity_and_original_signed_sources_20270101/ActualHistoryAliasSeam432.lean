import ActualHistoryIntegerMomentumPeriod432

/-! True alias residue permutation when a coarse momentum crosses
a 2π seam. The wrapped fine momentum acquires one true 2π period,
while every other coordinate unchanged. All L^4 aliases remain.
Works for special hard L=2 and ordinary variable widths. -/
noncomputable section
set_option maxHeartbeats 1500000
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators

def actualHistoryAliasShift432 (L:ℕ)(hL:0<L)(i:Fin 4):HistAlias L≃HistAlias L:=by
  letI:NeZero L:=⟨Nat.ne_of_gt hL⟩
  exact
    { toFun:=fun a j=>if j=i then a j+1 else a j
      invFun:=fun a j=>if j=i then a j-1 else a j
      left_inv:=by intro a; funext j; by_cases h:j=i <;> simp [h]
      right_inv:=by intro a; funext j; by_cases h:j=i <;> simp [h] }

def actualHistoryAliasWrap432 (L:ℕ)(i:Fin 4)(l:HistAlias L):ActualHistoryIntShift432:=
  fun j=>if j=i ∧ (l i).val+1=L then 1 else 0

theorem actualHistoryAliasShiftVal432 (L:ℕ)(hL:1<L)(i:Fin 4)(l:HistAlias L):
    (actualHistoryAliasShift432 L (by omega) i l i).val=((l i).val+1)%L:=by
  letI:NeZero L:=⟨by omega⟩
  simp [actualHistoryAliasShift432,Fin.val_add,Fin.val_ofNat,Nat.add_mod_mod,
    Nat.mod_eq_of_lt hL]

theorem actualHistoryAliasMomentumSeam432 (L:ℕ)(hL:1<L)
    (p:HistMomentum)(i:Fin 4)(l:HistAlias L):
    histAliasMomentum L (actualHistoryMomentumTranslate432 p (Pi.single i 1)) l=
      actualHistoryMomentumTranslate432
        (histAliasMomentum L p (actualHistoryAliasShift432 L (by omega) i l))
        (actualHistoryAliasWrap432 L i l):=by
  have hLc:(L:ℂ)≠0:=by exact_mod_cast (show L≠0 by omega)
  funext j
  by_cases hj:j=i
  · subst j
    have hv:=actualHistoryAliasShiftVal432 L hL i l
    by_cases hw:(l i).val+1=L
    · have hz:(actualHistoryAliasShift432 L (by omega) i l i).val=0:=by
        rw [hv,hw,Nat.mod_self]
      have hC:((l i).val:ℂ)+1=(L:ℂ):=by exact_mod_cast hw
      simp [histAliasMomentum,actualHistoryMomentumTranslate432,actualHistoryAliasWrap432,
        Pi.single_apply,hz,hw]
      field_simp [hLc]
      rw [←hC]
      ring
    · have hlt:(l i).val+1<L:=by have h:=(l i).isLt; omega
      rw [Nat.mod_eq_of_lt hlt] at hv
      simp [histAliasMomentum,actualHistoryMomentumTranslate432,actualHistoryAliasWrap432,
        Pi.single_apply,hv,hw]
      field_simp [hLc]
      ring
  · simp [histAliasMomentum,actualHistoryMomentumTranslate432,actualHistoryAliasShift432,
      actualHistoryAliasWrap432,Pi.single_apply,hj]

/-- Actual full alias covariance seam on the safe punctured
overlap. Only inherited Gmer agreement at the finitely inspected
true fine shifts is required, not nonperiodic pole factors. -/
theorem actualOrdinaryPoleCovarianceSeam432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(hL:1<step.L)
    (p:HistMomentum)(axis i:Fin 4)
    (hS:S.s (histScale step.L p)≠0)
    (hS':S.s (histScale step.L
      (actualHistoryMomentumTranslate432 p (Pi.single axis 1)))≠0)
    (hPrev:∀l:HistAlias step.L,
      let k:=histAliasMomentum step.L p (actualHistoryAliasShift432 step.L step.hL axis l)
      S.Gmer (actualHistoryMomentumTranslate432 k (actualHistoryAliasWrap432 step.L axis l)) i=
        S.Gmer k i):
    (actualOrdinaryPoleStep S step).Gmer
      (actualHistoryMomentumTranslate432 p (Pi.single axis 1)) i=
      (actualOrdinaryPoleStep S step).Gmer p i:=by
  rw [actualOrdinaryPoleStepFullCovariance432 S step _ i hS',
    actualOrdinaryPoleStepFullCovariance432 S step p i hS]
  congr 1
  congr 1
  let f:=fun l:HistAlias step.L=>
    let k:=histAliasMomentum step.L p l
    histFilter step.L step.J k i*histFilterStar step.L step.J k i*S.Gmer k i
  calc
    _=∑l:HistAlias step.L,f (actualHistoryAliasShift432 step.L step.hL axis l):=by
      apply Finset.sum_congr rfl
      intro l _
      dsimp [f]
      rw [actualHistoryAliasMomentumSeam432 step.L hL p axis l,
        actualHistFilterPeriod432,actualHistFilterStarPeriod432]
      rw [hPrev l]
    _=∑l:HistAlias step.L,f l:=(actualHistoryAliasShift432 step.L step.hL axis).sum_comp f

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistoryAliasMomentumSeam432
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryPoleCovarianceSeam432
