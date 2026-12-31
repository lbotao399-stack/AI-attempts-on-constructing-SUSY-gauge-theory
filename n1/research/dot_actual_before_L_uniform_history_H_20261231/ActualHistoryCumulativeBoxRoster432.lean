import ActualHistoryCumulativeBoxIncrement432
import ActualHistoryCumulativePrincipal432

/-! Literal prefix-width extra-box roster for admitted decreasing
J history. Each actual decrement creates exactly one prefix box;
no extra factor for constant J. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo

structure ActualHistBoxRoster432 where
  width:ℕ
  J:ℕ
  extra:List ℕ

def actualHistBoxRosterInitial432 (s:ActualOrdinaryHistoryStep):ActualHistBoxRoster432:=
  ⟨s.L,s.J,[]⟩

def actualHistBoxRosterAppend432 (r:ActualHistBoxRoster432)(s:ActualOrdinaryHistoryStep):
    ActualHistBoxRoster432:=
  ⟨s.L*r.width,s.J,if r.J=s.J then r.extra else r.extra++[r.width]⟩

def ActualHistBoxRoster432.extraValue (r:ActualHistBoxRoster432)(p:HistMomentum):ℂ:=
  (r.extra.map (fun n=>histBox n p)).prod

def ActualHistBoxRoster432.toState (r:ActualHistBoxRoster432):ActualHistCumulativeBoxState432:=
  ⟨r.width,r.J,r.extraValue⟩

def ActualHistBoxRoster432.value (r:ActualHistBoxRoster432)(p:HistMomentum):ℂ:=
  r.toState.value p

theorem actualHistBoxRosterAppendState432
    (r:ActualHistBoxRoster432)(s:ActualOrdinaryHistoryStep)
    (hJ:s.J≤r.J)(hJ':r.J≤s.J+1):
    (actualHistBoxRosterAppend432 r s).toState=actualHistAppendBoxState432 r.toState s:=by
  have hExtra:∀p,(actualHistBoxRosterAppend432 r s).extraValue p=
      (actualHistAppendBoxState432 r.toState s).extra p:=by
    intro p
    rw [actualHistAppendBoxStateExtra432 r.toState s hJ hJ' p]
    by_cases h:r.J=s.J <;>
      simp [actualHistBoxRosterAppend432,ActualHistBoxRoster432.extraValue,
        ActualHistBoxRoster432.toState,h,List.prod_append]
  cases r
  simp only [ActualHistBoxRoster432.toState,actualHistBoxRosterAppend432,
    actualHistAppendBoxState432] at *
  congr
  funext p
  exact hExtra p

theorem actualHistBoxRosterAppendValue432
    (r:ActualHistBoxRoster432)(s:ActualOrdinaryHistoryStep)
    (hR:r.width%2=1)(hs:s.L%2=1)(hJ:s.J≤r.J)(hJ':r.J≤s.J+1)
    (p:HistMomentum):
    (actualHistBoxRosterAppend432 r s).value p=
      r.value p*histBox s.L (actualHistScaleUp432 r.width p)^s.J:=by
  unfold ActualHistBoxRoster432.value
  rw [actualHistBoxRosterAppendState432 r s hJ hJ']
  exact actualHistAppendBoxStateValue432 r.toState s hR hs hJ p

def ActualHistOrdinaryAppendAdmitted432 (J:ℕ):List ActualOrdinaryHistoryStep→Prop
  | []=>True
  | s::ss=>s.L%2=1 ∧ 3≤s.L ∧ 4≤s.J ∧ s.J≤J ∧ J≤s.J+1 ∧
    ActualHistOrdinaryAppendAdmitted432 s.J ss

structure ActualHistBoxRosterMatches432 (r:ActualHistBoxRoster432)
    (C:ActualHistCumulative432):Prop where
  width:r.width=C.width
  odd:r.width%2=1
  value:∀p,r.value p=C.box p

theorem actualHistBoxRosterFoldMatches432
    (steps:List ActualOrdinaryHistoryStep)(r:ActualHistBoxRoster432)(C:ActualHistCumulative432)
    (hm:ActualHistBoxRosterMatches432 r C)(hA:ActualHistOrdinaryAppendAdmitted432 r.J steps):
    ActualHistBoxRosterMatches432 (steps.foldl actualHistBoxRosterAppend432 r)
      (steps.foldl actualHistAppendCumulative432 C):=by
  induction steps generalizing r C with
  | nil=>exact hm
  | cons s steps ih=>
    rcases hA with ⟨hodd,hL,hJ4,hJ,hJ',hRest⟩
    apply ih
    · constructor
      · simp [actualHistBoxRosterAppend432,actualHistAppendCumulative432,hm.width]
      · simp [actualHistBoxRosterAppend432,Nat.mul_mod,hodd,hm.odd]
      · intro p
        rw [actualHistBoxRosterAppendValue432 r s hm.odd hodd hJ hJ',hm.value,hm.width]
        rfl
    · exact hRest

theorem actualHistBoxRosterInitialMatches432 (s:ActualOrdinaryHistoryStep)
    (hs:s.L%2=1):
    ActualHistBoxRosterMatches432 (actualHistBoxRosterInitial432 s)
      (actualHistAppendCumulative432 actualHistEmptyCumulative432 s):=by
  have hOne:∀p:HistMomentum,actualHistScaleUp432 1 p=p:=by
    intro p; funext i; simp [actualHistScaleUp432]
  constructor
  · simp [actualHistBoxRosterInitial432,actualHistAppendCumulative432,actualHistEmptyCumulative432]
  · exact hs
  · intro p
    simp [ActualHistBoxRoster432.value,ActualHistBoxRoster432.toState,
      ActualHistBoxRoster432.extraValue,ActualHistCumulativeBoxState432.value,
      actualHistBoxRosterInitial432,actualHistAppendCumulative432,actualHistEmptyCumulative432,hOne]

/-- Actual folded cumulative B has the literal common box and
prefix increment product on the original physical history. -/
theorem actualHistBoxRosterCumulative432 (s:ActualOrdinaryHistoryStep)
    (steps:List ActualOrdinaryHistoryStep)(hs:s.L%2=1)
    (hA:ActualHistOrdinaryAppendAdmitted432 s.J steps):
    ActualHistBoxRosterMatches432 (steps.foldl actualHistBoxRosterAppend432
      (actualHistBoxRosterInitial432 s)) (actualHistCumulative432 (s::steps)):=
  actualHistBoxRosterFoldMatches432 steps _ _ (actualHistBoxRosterInitialMatches432 s hs) hA

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistBoxRosterCumulative432
