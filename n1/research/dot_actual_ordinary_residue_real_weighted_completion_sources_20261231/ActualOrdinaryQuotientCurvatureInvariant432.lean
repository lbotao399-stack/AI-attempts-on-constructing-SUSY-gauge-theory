import ActualOrdinaryQuotientPrincipalEnergy432

/-! Same actual raw six-face row on every gauge quotient
representative, before estimating it. No new physical energy
or projection is introduced. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators

theorem actualOrdinaryQuotientCurlInvariant432
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (a:HistAlias step.L→Fin 4→ℂ)(χ:ℂ)(l:HistAlias step.L)(f:HistTwo):
    let k:=histAliasMomentum step.L p l
    (∑i:Fin 4,histD1 k f i*actualOrdinaryQuotientFine432 step p a χ l i)=
      ∑i:Fin 4,histD1 k f i*a l i:=by
  dsimp only
  rw [actualHistD1FaceRead432,actualHistD1FaceRead432]
  unfold actualOrdinaryQuotientFine432
  ring

theorem actualOrdinaryQuotientRawGramInvariant432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (a:HistAlias step.L→Fin 4→ℂ)(χ:ℂ)(l:HistAlias step.L):
    let k:=histAliasMomentum step.L p l
    let v:=actualOrdinaryQuotientFine432 step p a χ l
    actualHistorySixFaceGram432 S k v v=
      actualHistorySixFaceGram432 S k (a l) (a l):=by
  dsimp only
  unfold actualHistorySixFaceGram432
  simp_rw [actualOrdinaryQuotientCurlInvariant432]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryQuotientRawGramInvariant432
