import ActualHistoryCumulativeBoxRosterMass432

/-! Every actual incremental prefix width is positive and at
most one third of its cumulative ordinary total. Used for
principal sinc log estimate, not an invented probability bank. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo

def ActualHistBoxRosterWidths432 (r:ActualHistBoxRoster432):Prop:=
  0<r.width ∧ ∀n∈r.extra,0<n ∧ 3*n≤r.width

theorem actualHistBoxRosterAppendWidths432 (r:ActualHistBoxRoster432)
    (s:ActualOrdinaryHistoryStep)(hR:ActualHistBoxRosterWidths432 r)(hL:3≤s.L):
    ActualHistBoxRosterWidths432 (actualHistBoxRosterAppend432 r s):=by
  constructor
  · exact Nat.mul_pos s.hL hR.1
  · intro n hn
    by_cases he:r.J=s.J
    · simp only [actualHistBoxRosterAppend432,he,if_true] at hn ⊢
      obtain ⟨hnp,hnb⟩:=hR.2 n hn
      exact ⟨hnp,hnb.trans (by
        simpa using Nat.mul_le_mul_right r.width (show 1≤s.L by omega))⟩
    · simp only [actualHistBoxRosterAppend432,he,if_false,List.mem_append,List.mem_singleton] at hn ⊢
      rcases hn with hn|rfl
      · obtain ⟨hnp,hnb⟩:=hR.2 n hn
        exact ⟨hnp,hnb.trans (by
          simpa using Nat.mul_le_mul_right r.width (show 1≤s.L by omega))⟩
      · exact ⟨hR.1,Nat.mul_le_mul_right r.width hL⟩

theorem actualHistBoxRosterFoldWidths432
    (steps:List ActualOrdinaryHistoryStep)(r:ActualHistBoxRoster432)
    (hR:ActualHistBoxRosterWidths432 r)(hL:∀s∈steps,3≤s.L):
    ActualHistBoxRosterWidths432 (steps.foldl actualHistBoxRosterAppend432 r):=by
  induction steps generalizing r with
  | nil=>exact hR
  | cons s steps ih=>
    exact ih _ (actualHistBoxRosterAppendWidths432 r s hR (hL s (by simp)))
      (fun t ht=>hL t (by simp [ht]))

theorem actualHistBoxRosterCumulativeWidths432 (s:ActualOrdinaryHistoryStep)
    (steps:List ActualOrdinaryHistoryStep)(hL:∀t∈steps,3≤t.L):
    ActualHistBoxRosterWidths432
      (steps.foldl actualHistBoxRosterAppend432 (actualHistBoxRosterInitial432 s)):=by
  apply actualHistBoxRosterFoldWidths432 steps
  · exact ⟨s.hL,by simp [actualHistBoxRosterInitial432]⟩
  · exact hL

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistBoxRosterCumulativeWidths432
