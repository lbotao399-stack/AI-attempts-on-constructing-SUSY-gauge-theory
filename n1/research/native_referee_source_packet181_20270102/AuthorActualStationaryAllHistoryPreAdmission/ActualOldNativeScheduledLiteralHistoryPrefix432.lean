import ActualHistoryUniformAdmissionAppend432
import ActualOldBareHistoryDefinitionCore432
import ActualOldNativeC3ScheduledAdjacentRows432
namespace Step17Source.Occupied.HardTwo
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1500000

/-- Prefixes of the actual admitted ordinary chronological list retain
the original step-admission relation. -/
theorem actualOldNativeAdmittedPrefix432(J:ℕ)(pre tail:List ActualOrdinaryHistoryStep)
    (hA:ActualHistOrdinaryAppendAdmitted432 J (pre++tail)):
    ActualHistOrdinaryAppendAdmitted432 J pre:=by
  induction pre generalizing J with
  | nil=>trivial
  | cons t ts ih=>
    rcases hA with ⟨hO,hL,hJ,hJK,hKJ,hT⟩
    exact ⟨hO,hL,hJ,hJK,hKJ,ih t.J hT⟩

theorem actualOldNativeAdmittedCurrentJLe432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (hA:ActualHistOrdinaryAppendAdmitted432 J steps):
    actualHistCurrentJ432 J steps≤J:=by
  induction steps generalizing J with
  | nil=>exact le_rfl
  | cons t ts ih=>
    rcases hA with ⟨_,_,_,hJK,_,hT⟩
    exact (ih t.J hT).trans hJK

theorem actualOldNativeAdmittedPrefixUniform432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (hA:ActualHistOrdinaryAppendAdmitted432 J steps):
    ActualHistUniformAdmission432 (actualHistCurrentJ432 J steps) steps:=by
  cases steps with
  | nil=>trivial
  | cons t ts=>
    rcases hA with ⟨hO,hL,hJ,_,_,hT⟩
    exact ⟨hO,hL,hJ,hT,rfl⟩

theorem actualOldNativeAdmittedNext432(J:ℕ)(pre post:List ActualOrdinaryHistoryStep)(s:ActualOrdinaryHistoryStep)
    (hA:ActualHistOrdinaryAppendAdmitted432 J (pre++s::post)):
    let Jnow:=actualHistCurrentJ432 J pre
    s.L%2=1∧3≤s.L∧4≤s.J∧s.J≤Jnow∧Jnow≤s.J+1:=by
  induction pre generalizing J with
  | nil=>exact ⟨hA.1,hA.2.1,hA.2.2.1,hA.2.2.2.1,hA.2.2.2.2.1⟩
  | cons t ts ih=>exact ih t.J hA.2.2.2.2.2

/-- At each actual ordinary cut, the prior chronological roster is the
literal list prefix, current J lies in the same initial finite index
range, the next step is genuinely admitted, and both the original
uniform-admission proof and the literal old diagonal history extend by
that very next step (not an independently refitted pole split). -/
theorem actualOldNativeScheduledLiteralHistoryPrefix432
    (J Jmax:ℕ)(hJ:J≤Jmax)(pre post:List ActualOrdinaryHistoryStep)(s:ActualOrdinaryHistoryStep)
    (hA:ActualHistOrdinaryAppendAdmitted432 J (pre++s::post)):
    let Jnow:=actualHistCurrentJ432 J pre
    ActualHistUniformAdmission432 Jnow pre ∧ Jnow≤Jmax ∧
    s.L%2=1∧3≤s.L∧4≤s.J∧s.J≤Jnow∧Jnow≤s.J+1∧
    ActualHistUniformAdmission432 s.J (pre++[s]) ∧
    actualOldDiagonalHistory432 (pre++[s])=actualOrdinaryPoleStep (actualOldDiagonalHistory432 pre) s:=by
  intro Jnow
  have hP:=actualOldNativeAdmittedPrefix432 J pre (s::post) hA
  have hU:=actualOldNativeAdmittedPrefixUniform432 J pre hP
  have hs:=actualOldNativeAdmittedNext432 J pre post s hA
  have hN:=actualHistUniformAdmissionSnoc432 Jnow pre s hU hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2
  exact ⟨hU,(actualOldNativeAdmittedCurrentJLe432 J pre hP).trans hJ,hs.1,hs.2.1,hs.2.2.1,
    hs.2.2.2.1,hs.2.2.2.2,hN,by simp [actualOldDiagonalHistory432,List.foldl_append]⟩
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeScheduledLiteralHistoryPrefix432
