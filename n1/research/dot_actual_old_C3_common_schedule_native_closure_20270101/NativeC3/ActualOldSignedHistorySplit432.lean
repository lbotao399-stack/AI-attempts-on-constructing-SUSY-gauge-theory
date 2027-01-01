import ActualOldSignedFilterPair432

/-! Exact signed permutation of every literal ordinary Wilson-start
history pole split. One true alias permutation, principal fixed, every
nonprincipal retained and same scalar noise. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

structure ActualOldSignedHistorySplit432 (S:ActualDiagonalPoleSplit)(σ:HistSignedCoord):Prop where
  s:∀p,S.s (histSignedMomentum σ p)=S.s p
  b:∀p,S.b (histSignedMomentum σ p)=S.b p
  a:∀p i,S.a (histSignedMomentum σ p) (σ.1 i)=S.a p i
  rem:∀p i,S.rem (histSignedMomentum σ p) (σ.1 i)=S.rem p i

theorem actualOldSignedHistoryGhat432 (S:ActualDiagonalPoleSplit)(σ:HistSignedCoord)
    (h:ActualOldSignedHistorySplit432 S σ)(p:HistMomentum)(i:Fin 4):
    S.Ghat (histSignedMomentum σ p) (σ.1 i)=S.Ghat p i:=by
  simp [ActualDiagonalPoleSplit.Ghat,h.s,h.a,h.rem]

theorem actualOldSignedHistoryGmer432 (S:ActualDiagonalPoleSplit)(σ:HistSignedCoord)
    (h:ActualOldSignedHistorySplit432 S σ)(p:HistMomentum)(i:Fin 4):
    S.Gmer (histSignedMomentum σ p) (σ.1 i)=S.Gmer p i:=by
  simp [ActualDiagonalPoleSplit.Gmer,h.s,actualOldSignedHistoryGhat432 S σ h]

theorem actualOldSignedHistoryStep432 (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (σ:HistSignedCoord)(h:ActualOldSignedHistorySplit432 S σ)(hodd:step.L%2=1):
    ActualOldSignedHistorySplit432 (actualOrdinaryPoleStep S step) σ:=by
  constructor
  · intro p
    simp [actualOrdinaryPoleStep,actualOldSignedScale432,h.s]
  · intro p
    simp [actualOrdinaryPoleStep,actualOldSignedScale432,h.b,actualOldHistBoxSigned432 step.L hodd]
  · intro p i
    simp [actualOrdinaryPoleStep,actualOldSignedScale432,h.a,actualOldHistFilterPairSigned432 step.L step.J hodd]
  · intro p i
    classical
    let l0:=histPrincipalAlias step.L step.hL
    let E:=actualOldSignedAliasEquiv432 step.L σ
    let F:=fun (p:HistMomentum)(i:Fin 4)(l:HistAlias step.L)=>
      let k:=histAliasMomentum step.L p l
      histFilter step.L step.J k i*histFilterStar step.L step.J k i*S.Gmer k i
    have hp:E l0=l0:=actualOldSignedAliasPrincipal432 step.L step.hL hodd σ
    have hF:∀l,F (histSignedMomentum σ p) (σ.1 i) (E l)=F p i l:=by
      intro l
      unfold F
      rw [show histAliasMomentum step.L (histSignedMomentum σ p) (E l)=histSignedMomentum σ (histAliasMomentum step.L p l)
        from actualOldSignedAliasMomentum432 step.L hodd σ p l]
      dsimp only
      rw [actualOldHistFilterPairSigned432 step.L step.J hodd,
        actualOldSignedHistoryGmer432 S σ h]
    have hFull:(∑l:HistAlias step.L,F (histSignedMomentum σ p) (σ.1 i) l)=
        ∑l:HistAlias step.L,F p i l:=by
      rw [←Equiv.sum_comp E (F (histSignedMomentum σ p) (σ.1 i))]
      exact Finset.sum_congr rfl (fun l _=>hF l)
    have hZero:F (histSignedMomentum σ p) (σ.1 i) l0=F p i l0:=by simpa only [hp] using hF l0
    have hTail:(∑l∈Finset.univ.erase l0,F (histSignedMomentum σ p) (σ.1 i) l)=
        ∑l∈Finset.univ.erase l0,F p i l:=by
      have h1:=Finset.sum_erase_add (s:=Finset.univ) (f:=F (histSignedMomentum σ p) (σ.1 i)) (Finset.mem_univ l0)
      have h2:=Finset.sum_erase_add (s:=Finset.univ) (f:=F p i) (Finset.mem_univ l0)
      rw [hFull] at h1
      rw [hZero] at h1
      exact add_right_cancel (h1.trans h2.symm)
    unfold actualOrdinaryPoleStep
    change
      (histFilter step.L step.J (histScale step.L (histSignedMomentum σ p)) (σ.1 i)*
        histFilterStar step.L step.J (histScale step.L (histSignedMomentum σ p)) (σ.1 i)*
          S.rem (histScale step.L (histSignedMomentum σ p)) (σ.1 i)+
        ∑l∈Finset.univ.erase l0,F (histSignedMomentum σ p) (σ.1 i) l)/(step.L:ℂ)^4+(step.κ:ℂ)⁻¹=
      (histFilter step.L step.J (histScale step.L p) i*histFilterStar step.L step.J (histScale step.L p) i*
        S.rem (histScale step.L p) i+∑l∈Finset.univ.erase l0,F p i l)/(step.L:ℂ)^4+(step.κ:ℂ)⁻¹
    rw [hTail,actualOldSignedScale432,h.rem,actualOldHistFilterPairSigned432 step.L step.J hodd]

theorem actualOldSignedHistoryFold432 (S:ActualDiagonalPoleSplit)(steps:List ActualOrdinaryHistoryStep)
    (σ:HistSignedCoord)(hS:ActualOldSignedHistorySplit432 S σ)(hL:∀s∈steps,s.L%2=1):
    ActualOldSignedHistorySplit432 (steps.foldl actualOrdinaryPoleStep S) σ:=by
  induction steps generalizing S with
  | nil=>exact hS
  | cons step steps ih=>
    exact ih _ (actualOldSignedHistoryStep432 S step σ hS (hL step (by simp)))
      (fun s hs=>hL s (by simp [hs]))

theorem actualOldSignedBareHistory432 (steps:List ActualOrdinaryHistoryStep)(σ:HistSignedCoord)
    (hL:∀s∈steps,s.L%2=1):
    ActualOldSignedHistorySplit432 (actualOrdinaryBareDiagonalHistory432 steps) σ:=
  actualOldSignedHistoryFold432 actualOrdinaryBarePoleSplit432 steps σ
    ⟨actualOldHistDeltaSigned432 σ,fun _=>rfl,fun _ _=>rfl,fun _ _=>rfl⟩ hL

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldSignedHistoryStep432
#print axioms Step17Source.Occupied.HardTwo.actualOldSignedBareHistory432
