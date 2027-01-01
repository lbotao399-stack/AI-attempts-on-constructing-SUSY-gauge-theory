import ActualOldTScalarReality432

/-! Correct actual T individual real-momentum matrix factors.
All actual S,Hdelta,R aliases remain literal, with the incoming
H in corrected Hdelta. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualHistHscalarEven432(S:ActualDiagonalPoleSplit)(h:ActualHistoryEvenSplit432 S)
    (p:HistMomentum):actualRegularHscalar S (-p)=actualRegularHscalar S p:=by
  unfold actualRegularHscalar
  simp only [neg_neg,ActualDiagonalPoleSplit.Ghat,h.s,h.a,h.rem,histQstar]
  rw [mul_comm (S.b (-p)) (S.b p)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem actualHistF1ReverseConj432(step:ActualOrdinaryHistoryStep)(k:HistMomentum)(hk:∀i,(k i).im=0):
    histF1Diag step (-k)=(histF1Diag step k).map star:=by
  ext i j
  by_cases h:i=j
  · subst j
    simpa [histF1Diag,histFilterStar,Matrix.diagonal_apply] using actualHistFilterConj432 step.L step.J k hk i
  · simp [histF1Diag,Matrix.diagonal_apply,h]

theorem actualHistF2EntryReverseConj432(step:ActualOrdinaryHistoryStep)(k:HistMomentum)
    (hk:∀i,(k i).im=0)(I:HistFace 2):
    histF2Entry step (-k) I=star (histF2Entry step k I):=by
  unfold histF2Entry histLocalBoxPower
  rw [star_mul',star_pow,←actualHistBoxConj432 step.L k hk,star_prod]
  apply congrArg (fun z:ℂ=>histBox step.L (-k)^step.J*z)
  apply Finset.prod_congr rfl
  intro i _
  exact actualHistLineConj432 step.L k hk i

theorem actualHistF2ReverseConj432(step:ActualOrdinaryHistoryStep)(k:HistMomentum)(hk:∀i,(k i).im=0):
    histF2Diag step (-k)=(histF2Diag step k).map star:=by
  ext i j
  by_cases h:i=j
  · subst j
    simpa [histF2Diag,Matrix.diagonal_apply] using actualHistF2EntryReverseConj432 step k hk i
  · simp [histF2Diag,Matrix.diagonal_apply,h]

theorem actualHistF2InvReverseConj432(step:ActualOrdinaryHistoryStep)(k:HistMomentum)(hk:∀i,(k i).im=0):
    histF2InvDiag step (-k)=(histF2InvDiag step k).map star:=by
  ext i j
  by_cases h:i=j
  · subst j
    simp [histF2InvDiag,Matrix.diagonal_apply,actualHistF2EntryReverseConj432 step k hk,star_inv₀]
  · simp [histF2InvDiag,Matrix.diagonal_apply,h]

theorem actualHistD1ReverseConj432(p:HistMomentum)(hp:∀i,(p i).im=0):
    histD1 (-p)=(histD1 p).map star:=by
  ext I J
  unfold histD1
  simp only [Matrix.map_apply,star_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi:I.val.erase i={J}
  · simp [hi]
    exact actualHistQStarReal432 p hp i
  · simp [hi]

theorem actualHistD1StarReverseConj432(p:HistMomentum)(hp:∀i,(p i).im=0):
    histD1star (-p)=(histD1star p).map star:=by
  have h:=actualHistD1ReverseConj432 (-p) (fun i=>by simp [hp i])
  unfold histD1star
  ext I J
  simp only [neg_neg,Matrix.transpose_apply,Matrix.map_apply] at *
  exact congrFun (congrFun h J) I

theorem actualHistDiagReverseConj432 {I:Type}[DecidableEq I]
    (f g:I→ℂ)(h:∀i,g i=star (f i)):
    Matrix.diagonal g=(Matrix.diagonal f).map star:=by
  ext i j
  by_cases hi:i=j
  · subst j; simp [h]
  · simp [Matrix.diagonal_apply,hi]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistF2InvReverseConj432
#print axioms Step17Source.Occupied.HardTwo.actualHistD1StarReverseConj432
#print axioms Step17Source.Occupied.HardTwo.actualHistHscalarEven432
