import ActualHistoryCumulativePullUniform432
import ActualHistoryCumulativeNoiseSuffix432

/-! Exact original chronological index admission and current
coarsest J. Every nonempty actual suffix has the same final J,
so the numeric filter constants do not depend on finer order. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo

def actualHistCurrentJ432 (J:ℕ)(steps:List ActualOrdinaryHistoryStep):ℕ:=
  steps.foldl (fun _ s=>s.J) J

def ActualHistUniformAdmission432 (J:ℕ):List ActualOrdinaryHistoryStep→Prop
  | []=>True
  | s::ss=>s.L%2=1 ∧ 3≤s.L ∧ 4≤s.J ∧
    ActualHistOrdinaryAppendAdmitted432 s.J ss ∧ actualHistCurrentJ432 s.J ss=J

theorem actualHistAdmissionTail432 (J:ℕ)(s:ActualOrdinaryHistoryStep)
    (ss:List ActualOrdinaryHistoryStep)(h:ActualHistUniformAdmission432 J (s::ss)):
    ActualHistUniformAdmission432 J ss:=by
  cases ss with
  | nil=>trivial
  | cons t tt=>
    rcases h with ⟨_,_,_,hA,hJ⟩
    rcases hA with ⟨hOdd,hL,hJ4,_,_,hTail⟩
    exact ⟨hOdd,hL,hJ4,hTail,hJ⟩

theorem actualHistAdmissionSuffix432 (J:ℕ)(pre tail:List ActualOrdinaryHistoryStep)
    (h:ActualHistUniformAdmission432 J (pre++tail)):
    ActualHistUniformAdmission432 J tail:=by
  induction pre with
  | nil=>exact h
  | cons s pre ih=>exact ih (actualHistAdmissionTail432 J s (pre++tail) h)

theorem actualHistAppendAdmittedWidths432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(h:ActualHistOrdinaryAppendAdmitted432 J steps):
    ∀s∈steps,s.L%2=1 ∧ 3≤s.L ∧ 4≤s.J:=by
  induction steps generalizing J with
  | nil=>simp
  | cons s steps ih=>
    rcases h with ⟨hOdd,hL,hJ4,_,_,hTail⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact ⟨hOdd,hL,hJ4⟩
    · exact ih s.J hTail t ht

theorem actualHistAdmissionWidths432 (J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (h:ActualHistUniformAdmission432 J steps):
    ∀s∈steps,s.L%2=1 ∧ 3≤s.L ∧ 4≤s.J:=by
  cases steps with
  | nil=>simp
  | cons s ss=>
    rcases h with ⟨hOdd,hL,hJ4,hA,_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact ⟨hOdd,hL,hJ4⟩
    · exact actualHistAppendAdmittedWidths432 s.J ss hA t ht

theorem actualHistBoxRosterFinalJ432 (steps:List ActualOrdinaryHistoryStep)(r:ActualHistBoxRoster432):
    (steps.foldl actualHistBoxRosterAppend432 r).J=actualHistCurrentJ432 r.J steps:=by
  induction steps generalizing r with
  | nil=>rfl
  | cons s steps ih=>exact ih _

structure ActualHistUniformRosterReceipt432 (J:ℕ)(C:ActualHistCumulative432):Prop where
  roster:∃r:ActualHistBoxRoster432,
    r.J=J ∧ C=actualHistRosterAsCumulative432 r∧
    ActualHistBoxRosterWidths432 r ∧ r.width%2=1∧actualHistBoxRosterRatioMass432 r≤1

theorem actualHistUniformRosterReceiptFromHistory432 (J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (h:ActualHistUniformAdmission432 J steps)(hn:steps≠[]):
    ActualHistUniformRosterReceipt432 J (actualHistCumulative432 steps):=by
  cases steps with
  | nil=>exact False.elim (hn rfl)
  | cons s ss=>
    rcases h with ⟨hOdd,hL,hJ4,hA,hJ⟩
    let r:=ss.foldl actualHistBoxRosterAppend432 (actualHistBoxRosterInitial432 s)
    have hss:∀t∈ss,3≤t.L:=fun t ht=>(actualHistAppendAdmittedWidths432 s.J ss hA t ht).2.1
    have hMatch:=actualHistBoxRosterCumulative432 s ss hOdd hA
    have hR:ActualHistBoxRosterWidths432 r:=actualHistBoxRosterCumulativeWidths432 s ss hss
    have hM:actualHistBoxRosterRatioMass432 r≤1:=actualHistBoxRosterCumulativeMassCap432 s ss hss
    have hJR:r.J=J:=(actualHistBoxRosterFinalJ432 ss _).trans hJ
    have hEq:actualHistCumulative432 (s::ss)=actualHistRosterAsCumulative432 r:=by
      unfold actualHistRosterAsCumulative432
      cases C:actualHistCumulative432 (s::ss) with
      | mk width box=>
        have hw:=hMatch.width
        have hv:=hMatch.value
        simp only [C] at hw hv
        congr
        · exact hw.symm
        · funext p; exact (hv p).symm
    exact ⟨⟨r,hJR,hEq,hR,hMatch.odd,hM⟩⟩

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistUniformRosterReceiptFromHistory432
