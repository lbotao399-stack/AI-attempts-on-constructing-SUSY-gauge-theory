import ActualHistoryUniformAdmissionRoster432

/-! Original chronological admission extends by the true next
stored odd ordinary step. Current coarsest filter index is
updated literally, not supplied as an external history bound. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo

theorem actualHistCurrentJSnoc432 (J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (s:ActualOrdinaryHistoryStep):
    actualHistCurrentJ432 J (steps++[s])=s.J:=by
  simp [actualHistCurrentJ432,List.foldl_append]

theorem actualHistAppendAdmittedSnoc432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(s:ActualOrdinaryHistoryStep)
    (h:ActualHistOrdinaryAppendAdmitted432 J steps)
    (hOdd:s.L%2=1)(hL:3≤s.L)(hJ4:4≤s.J)
    (hJ:s.J≤actualHistCurrentJ432 J steps)
    (hJ':actualHistCurrentJ432 J steps≤s.J+1):
    ActualHistOrdinaryAppendAdmitted432 J (steps++[s]):=by
  induction steps generalizing J with
  | nil =>
    exact ⟨hOdd,hL,hJ4,hJ,hJ',trivial⟩
  | cons t ts ih =>
    rcases h with ⟨h1,h2,h3,h4,h5,hTail⟩
    exact ⟨h1,h2,h3,h4,h5,ih t.J hTail hJ hJ'⟩

theorem actualHistUniformAdmissionSnoc432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(s:ActualOrdinaryHistoryStep)
    (h:ActualHistUniformAdmission432 J steps)
    (hOdd:s.L%2=1)(hL:3≤s.L)(hJ4:4≤s.J)
    (hJ:s.J≤J)(hJ':J≤s.J+1):
    ActualHistUniformAdmission432 s.J (steps++[s]):=by
  cases steps with
  | nil =>
    exact ⟨hOdd,hL,hJ4,trivial,rfl⟩
  | cons t ts =>
    rcases h with ⟨h1,h2,h3,hTail,hCurrent⟩
    exact ⟨h1,h2,h3,actualHistAppendAdmittedSnoc432 t.J ts s hTail hOdd hL hJ4
      (hCurrent.symm ▸ hJ) (hCurrent.symm ▸ hJ'),actualHistCurrentJSnoc432 t.J ts s⟩

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistUniformAdmissionSnoc432
