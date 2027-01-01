import ActualOldOrdinaryVariableSpinGraphAliasGrouping432
import ActualHistoryCumulativeBoxRosterWidth432
/-! Exact spin J−1 history has the same admitted decreasing-order
prefix-box roster when read fine-to-coarse. No depth factor.
Actual coarse-to-fine variable spin filter from p220, true shift
of each exponent, existing native roster append and mass/width caps. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
set_option maxHeartbeats 1000000

def actualOldOrdinarySpinStep432(s:ActualOrdinaryHistoryStep):ActualOrdinaryHistoryStep:=
  ⟨s.L,s.hL,s.J-1,s.κ⟩

def actualOldOrdinarySpinRoster432:List ActualOrdinaryHistoryStep→ActualHistBoxRoster432
  | []=>⟨1,0,[]⟩
  | [s]=>actualHistBoxRosterInitial432 (actualOldOrdinarySpinStep432 s)
  | s::t::tail=>actualHistBoxRosterAppend432 (actualOldOrdinarySpinRoster432 (t::tail))
      (actualOldOrdinarySpinStep432 s)

def ActualOldOrdinarySpinAdmitted432:List ActualOrdinaryHistoryStep→Prop
  | []=>True
  | [s]=>s.L%2=1 ∧ 3≤s.L ∧ 2≤s.J
  | s::t::tail=>s.L%2=1 ∧ 3≤s.L ∧ 2≤s.J ∧ s.J≤t.J ∧ t.J≤s.J+1 ∧
      ActualOldOrdinarySpinAdmitted432 (t::tail)

theorem actualOldOrdinarySpinRosterWidth432(steps:List ActualOrdinaryHistoryStep):
    (actualOldOrdinarySpinRoster432 steps).width=actualOldOrdinarySpinWidthLiteral432 steps:=by
  induction steps with
  | nil=>rfl
  | cons s tail ih=>
    cases tail with
    | nil=>simp [actualOldOrdinarySpinRoster432,actualHistBoxRosterInitial432,
        actualOldOrdinarySpinStep432,actualOldOrdinarySpinWidthLiteral432]
    | cons t ts=>
      simp only [actualOldOrdinarySpinRoster432,actualOldOrdinarySpinWidthLiteral432,
        actualHistBoxRosterAppend432,actualOldOrdinarySpinStep432]
      rw [ih]
      rfl

theorem actualOldOrdinarySpinRosterOrder432(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep):
    (actualOldOrdinarySpinRoster432 (s::tail)).J=s.J-1:=by
  cases tail <;> rfl

theorem actualOldOrdinarySpinRosterExact432(steps:List ActualOrdinaryHistoryStep)
    (h:ActualOldOrdinarySpinAdmitted432 steps):
    (actualOldOrdinarySpinRoster432 steps).width%2=1 ∧
    ActualHistBoxRosterWidths432 (actualOldOrdinarySpinRoster432 steps) ∧
    actualHistBoxRosterRatioMass432 (actualOldOrdinarySpinRoster432 steps)≤1 ∧
    ∀q,(actualOldOrdinarySpinRoster432 steps).value q=actualOldOrdinarySpinFilterLiteral432 steps q:=by
  induction steps with
  | nil=>
    simp [actualOldOrdinarySpinRoster432,ActualHistBoxRosterWidths432,
      actualHistBoxRosterRatioMass432,actualHistBoxRosterWidthSum432,
      ActualHistBoxRoster432.value,ActualHistBoxRoster432.toState,
      ActualHistCumulativeBoxState432.value,ActualHistBoxRoster432.extraValue,
      actualOldOrdinarySpinFilterLiteral432]
  | cons s tail ih=>
    cases tail with
    | nil=>
      rcases h with ⟨ho,hs,hj⟩
      refine ⟨ho,⟨s.hL,by simp [actualOldOrdinarySpinRoster432,actualHistBoxRosterInitial432]⟩,?_,?_⟩
      · simp [actualOldOrdinarySpinRoster432,actualHistBoxRosterInitial432,
          actualHistBoxRosterRatioMass432,actualHistBoxRosterWidthSum432]
      · intro q
        simp [actualOldOrdinarySpinRoster432,actualHistBoxRosterInitial432,
          ActualHistBoxRoster432.value,ActualHistBoxRoster432.toState,
          ActualHistCumulativeBoxState432.value,ActualHistBoxRoster432.extraValue,actualOldOrdinarySpinStep432,
          actualOldOrdinarySpinFilterLiteral432,actualOldOrdinarySpinWidthLiteral432]
    | cons t ts=>
      rcases h with ⟨ho,hs,hj,hm,hm',ht⟩
      rcases ih ht with ⟨hO,hW,hM,hV⟩
      let r:=actualOldOrdinarySpinRoster432 (t::ts)
      let z:=actualOldOrdinarySpinStep432 s
      change r.width % 2 = 1 at hO
      change (actualHistBoxRosterAppend432 r z).width%2=1 ∧
        ActualHistBoxRosterWidths432 (actualHistBoxRosterAppend432 r z) ∧
        actualHistBoxRosterRatioMass432 (actualHistBoxRosterAppend432 r z)≤1 ∧
        ∀q,(actualHistBoxRosterAppend432 r z).value q=actualOldOrdinarySpinFilterLiteral432 (s::t::ts) q
      have hJ:r.J=t.J-1:=actualOldOrdinarySpinRosterOrder432 t ts
      have hZ:z.J=s.J-1:=rfl
      have hJ1:z.J≤r.J:=by omega
      have hJ2:r.J≤z.J+1:=by omega
      refine ⟨?_,actualHistBoxRosterAppendWidths432 r z hW hs,
        actualHistBoxRosterAppendMassCap432 r z hW.1 hs hM,?_⟩
      · simp [actualHistBoxRosterAppend432,z,actualOldOrdinarySpinStep432,Nat.mul_mod,ho,hO]
      · intro q
        rw [actualHistBoxRosterAppendValue432 r z hO ho hJ1 hJ2 q]
        change r.value q*histBox s.L (actualHistScaleUp432 r.width q)^(s.J-1)=_
        rw [hV q,actualOldOrdinarySpinRosterWidth432 (t::ts)]
        rw [actualOldOrdinarySpinFilterLiteral432]
        exact mul_comm _ _
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinarySpinRosterWidth432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinarySpinRosterOrder432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinarySpinRosterExact432
