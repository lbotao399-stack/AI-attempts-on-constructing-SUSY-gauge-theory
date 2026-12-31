import ActualHistorySignedCoordinateFilters432

/-! Exact actual signed-coordinate metric covariance, including
true asymmetric hard2 initial alias wraps and distinct bare
Wilson history. The recursive regular split is never evaluated
meromorphically at the principal zero. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

structure ActualHistorySignedSplit432 (S:ActualDiagonalPoleSplit)
    (h:ActualHistorySignedCoordinate432):Prop where
  s:∀p,S.s (actualHistorySignedMomentum432 h p)=S.s p
  b:∀p,S.b (actualHistorySignedMomentum432 h p)=S.b p
  a:∀p i,S.a (actualHistorySignedMomentum432 h p) i=S.a p (h.1 i)
  rem:∀p i,S.rem (actualHistorySignedMomentum432 h p) i=S.rem p (h.1 i)

theorem actualHistorySignedGhat432 (S:ActualDiagonalPoleSplit)(h:ActualHistorySignedCoordinate432)
    (hS:ActualHistorySignedSplit432 S h)(p:HistMomentum)(i:Fin 4):
    S.Ghat (actualHistorySignedMomentum432 h p) i=S.Ghat p (h.1 i):=by
  simp [ActualDiagonalPoleSplit.Ghat,hS.s,hS.a,hS.rem]

theorem actualHistorySignedGmer432 (S:ActualDiagonalPoleSplit)(h:ActualHistorySignedCoordinate432)
    (hS:ActualHistorySignedSplit432 S h)(p:HistMomentum)(i:Fin 4):
    S.Gmer (actualHistorySignedMomentum432 h p) i=S.Gmer p (h.1 i):=by
  simp [ActualDiagonalPoleSplit.Gmer,actualHistorySignedGhat432 S h hS,hS.s]

theorem actualBareSignedSplit432 (h:ActualHistorySignedCoordinate432):
    ActualHistorySignedSplit432 actualOrdinaryBarePoleSplit432 h:=by
  constructor
  · exact actualHistorySignedDelta432 h
  · intro p; rfl
  · intro p i; rfl
  · intro p i; rfl

def actualHardSignedAlias432 (h:ActualHistorySignedCoordinate432):Equiv.Perm (HistAlias 2) where
  toFun l i:=l (h.1 i)
  invFun l i:=l (h.1.symm i)
  left_inv l:=by funext i; simp
  right_inv l:=by funext i; simp

def actualHardSignedWrap432 (h:ActualHistorySignedCoordinate432)(l:HistAlias 2):ActualHistoryIntShift432:=
  fun i=>if h.2 i then 0 else (l (h.1 i)).val

theorem actualHardSignedAliasMomentum432 (h:ActualHistorySignedCoordinate432)
    (p:HistMomentum)(l:HistAlias 2):
    histAliasMomentum 2 (actualHistorySignedMomentum432 h p) (actualHardSignedAlias432 h l)=
      actualHistoryMomentumTranslate432 (actualHistorySignedMomentum432 h (histAliasMomentum 2 p l))
        (actualHardSignedWrap432 h l):=by
  funext i
  unfold histAliasMomentum actualHistoryMomentumTranslate432 actualHistorySignedMomentum432
    actualHardSignedAlias432 actualHardSignedWrap432
  dsimp
  by_cases hi:h.2 i <;> simp [hi] <;> ring

theorem actualHardSignedSplit432 (h:ActualHistorySignedCoordinate432):
    ActualHistorySignedSplit432 actualHardTwoPoleSplit h:=by
  constructor
  · intro p
    simp [actualHardTwoPoleSplit,actualHistorySignedScale432,actualHistorySignedDelta432]
  · intro p; rfl
  · intro p i
    unfold actualHardTwoPoleSplit
    rw [actualHistorySignedScale432,actualHistorySignedLinePair432]
  · intro p i
    classical
    let l0:=histPrincipalAlias 2 (by decide)
    let E:=actualHardSignedAlias432 h
    let F:=fun (l:HistAlias 2)=>let k:=histAliasMomentum 2 (actualHistorySignedMomentum432 h p) l
      histLine 2 k i*histLine 2 (-k) i/histDelta k
    let G:=fun (l:HistAlias 2)=>let k:=histAliasMomentum 2 p l
      histLine 2 k (h.1 i)*histLine 2 (-k) (h.1 i)/histDelta k
    have hp:E l0=l0:=by funext j; rfl
    have hF:∀l,F (E l)=G l:=by
      intro l
      unfold F G E
      rw [actualHardSignedAliasMomentum432,actualHistoryNegTranslate432,
        actualHistLinePeriod432,actualHistLinePeriod432,actualHistDeltaPeriod432,
        actualHistorySignedLinePair432,actualHistorySignedDelta432]
    have hFull:(∑l:HistAlias 2,F l)=∑l:HistAlias 2,G l:=by
      rw [←E.sum_comp F]
      exact Finset.sum_congr rfl (fun l _=>hF l)
    have hZero:F l0=G l0:=by simpa only [hp] using hF l0
    have hTail:(∑l∈Finset.univ.erase l0,F l)=∑l∈Finset.univ.erase l0,G l:=by
      have h1:=Finset.sum_erase_add (s:=Finset.univ) (f:=F) (Finset.mem_univ l0)
      have h2:=Finset.sum_erase_add (s:=Finset.univ) (f:=G) (Finset.mem_univ l0)
      rw [hFull,hZero] at h1
      exact add_right_cancel (h1.trans h2.symm)
    change (∑l∈Finset.univ.erase l0,F l)/16=(∑l∈Finset.univ.erase l0,G l)/16
    rw [hTail]

theorem actualOrdinarySignedSplitStep432 (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (h:ActualHistorySignedCoordinate432)(hS:ActualHistorySignedSplit432 S h)(hodd:step.L%2=1):
    ActualHistorySignedSplit432 (actualOrdinaryPoleStep S step) h:=by
  constructor
  · intro p
    simp [actualOrdinaryPoleStep,actualHistorySignedScale432,hS.s]
  · intro p
    simp [actualOrdinaryPoleStep,actualHistorySignedScale432,hS.b,actualHistorySignedBox432 h step.L hodd]
  · intro p i
    unfold actualOrdinaryPoleStep
    rw [actualHistorySignedScale432,actualHistorySignedFilterPair432 h step.L step.J hodd,hS.a]
  · intro p i
    classical
    let l0:=histPrincipalAlias step.L step.hL
    let E:=actualHistorySignedAlias432 h step.L
    let F:=fun (l:HistAlias step.L)=>let k:=histAliasMomentum step.L
      (actualHistorySignedMomentum432 h p) l
      histFilter step.L step.J k i*histFilterStar step.L step.J k i*S.Gmer k i
    let G:=fun (l:HistAlias step.L)=>let k:=histAliasMomentum step.L p l
      histFilter step.L step.J k (h.1 i)*histFilterStar step.L step.J k (h.1 i)*S.Gmer k (h.1 i)
    have hp:E l0=l0:=actualHistorySignedAliasPrincipal432 h step.L step.hL hodd
    have hF:∀l,F (E l)=G l:=by
      intro l
      unfold F G E
      rw [actualHistorySignedAliasMomentum432 h step.L hodd p l,
        actualHistorySignedFilterPair432 h step.L step.J hodd,actualHistorySignedGmer432 S h hS]
    have hFull:(∑l:HistAlias step.L,F l)=∑l:HistAlias step.L,G l:=by
      rw [←E.sum_comp F]
      exact Finset.sum_congr rfl (fun l _=>hF l)
    have hZero:F l0=G l0:=by simpa only [hp] using hF l0
    have hTail:(∑l∈Finset.univ.erase l0,F l)=∑l∈Finset.univ.erase l0,G l:=by
      have h1:=Finset.sum_erase_add (s:=Finset.univ) (f:=F) (Finset.mem_univ l0)
      have h2:=Finset.sum_erase_add (s:=Finset.univ) (f:=G) (Finset.mem_univ l0)
      rw [hFull,hZero] at h1
      exact add_right_cancel (h1.trans h2.symm)
    change
      (histFilter step.L step.J (histScale step.L (actualHistorySignedMomentum432 h p)) i*
        histFilterStar step.L step.J (histScale step.L (actualHistorySignedMomentum432 h p)) i*
        S.rem (histScale step.L (actualHistorySignedMomentum432 h p)) i+
        ∑l∈Finset.univ.erase l0,F l)/(step.L:ℂ)^4+(step.κ:ℂ)⁻¹=
      (histFilter step.L step.J (histScale step.L p) (h.1 i)*
        histFilterStar step.L step.J (histScale step.L p) (h.1 i)*S.rem (histScale step.L p) (h.1 i)+
        ∑l∈Finset.univ.erase l0,G l)/(step.L:ℂ)^4+(step.κ:ℂ)⁻¹
    rw [hTail,actualHistorySignedScale432,actualHistorySignedFilterPair432 h step.L step.J hodd,hS.rem]

theorem actualHistorySignedSplitFold432 (S:ActualDiagonalPoleSplit)(steps:List ActualOrdinaryHistoryStep)
    (h:ActualHistorySignedCoordinate432)(hS:ActualHistorySignedSplit432 S h)(hL:∀s∈steps,s.L%2=1):
    ActualHistorySignedSplit432 (steps.foldl actualOrdinaryPoleStep S) h:=by
  induction steps generalizing S with
  | nil=>exact hS
  | cons step steps ih=>exact ih _ (actualOrdinarySignedSplitStep432 S step h hS (hL step (by simp)))
      (fun s hs=>hL s (by simp [hs]))

def actualHistorySignedFace432 (h:ActualHistorySignedCoordinate432)(I:HistFace 2):HistFace 2:=
  ⟨I.val.map h.1.toEmbedding,by simp [I.property]⟩

theorem actualHistorySignedHscalar432 (S:ActualDiagonalPoleSplit)(h:ActualHistorySignedCoordinate432)
    (hS:ActualHistorySignedSplit432 S h)(p:HistMomentum):
    actualRegularHscalar S (actualHistorySignedMomentum432 h p)=actualRegularHscalar S p:=by
  unfold actualRegularHscalar
  rw [←actualHistorySignedMomentumNeg432,hS.b,hS.b]
  simp_rw [actualHistorySignedQPair432,hS.rem,hS.a,actualHistorySignedGhat432 S h hS]
  rw [h.1.sum_comp]

theorem actualHistorySignedHentry432 (S:ActualDiagonalPoleSplit)(h:ActualHistorySignedCoordinate432)
    (hS:ActualHistorySignedSplit432 S h)(p:HistMomentum)(I:HistFace 2):
    actualRegularHentry S (actualHistorySignedMomentum432 h p) I=
      actualRegularHentry S p (actualHistorySignedFace432 h I):=by
  unfold actualRegularHentry actualHistorySignedFace432
  rw [actualHistorySignedHscalar432 S h hS]
  simp [actualHistorySignedGhat432 S h hS,Finset.prod_map]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistorySignedHentry432
