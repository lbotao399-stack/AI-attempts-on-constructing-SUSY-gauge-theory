import ActualOldOrdinaryOriginalStructuralShape432
import ActualOldOrdinaryCountablePositiveLinear432
/-! Original identity primitive and right identity occurrence.
Zero-degree entries at distinct intermediate labels are genuinely
zero, not discarded before complete countable summation. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators ENNReal Matrix
set_option maxHeartbeats 1000000
variable {I J Read:Type}[DecidableEq J]

theorem actualOldOrdinaryOriginalGroupedRightOnePriced432(N:ℕ)
    (A F:ActualCountableColorPath I J Read)(h:ActualOldOrdinaryOriginalShape432 A F)
    (site:I→Fin 4→ZMod N)(U:((Fin 4→ZMod N)×Fin 4)→SU2)
    (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ)(i:I)(j k:J)(p:A.Path i j)(u v:Fin 3):
    let O:ActualCountableColorPath J J Read:=ActualCountableColorPath.one
    let H:=h.mul (ActualOldOrdinaryOriginalShape432.refl O)
    let G:=actualOldOrdinaryOriginalGroupedEnd432 N (A.mul O) (F.mul O) H.equiv site U readF a
    let G0:=actualOldOrdinaryOriginalGroupedEnd432 N A F h.equiv site U readF a
    G.pricedEntry i k ⟨j,(p,())⟩ u v=if hj:j=k then G0.pricedEntry i k (hj ▸ p) u v else 0:=by
  by_cases hj:j=k
  · subst k
    simp [ActualCountableColorPath.pricedEntry, actualOldOrdinaryOriginalGroupedEnd432,
      ActualCountableColorPath.mul,ActualCountableColorPath.one,ActualOldOrdinaryOriginalShape432.mul,
      ActualOldOrdinaryOriginalShape432.refl,actualOldOrdinaryOriginalProductShape432]
  · simp [hj,ActualCountableColorPath.pricedEntry, actualOldOrdinaryOriginalGroupedEnd432,
      ActualCountableColorPath.mul,ActualCountableColorPath.one,ActualOldOrdinaryOriginalShape432.mul,
      ActualOldOrdinaryOriginalShape432.refl,actualOldOrdinaryOriginalProductShape432]

theorem actualOldOrdinaryOriginalGroupedRightOneMass432(N:ℕ)
    (A F:ActualCountableColorPath I J Read)(h:ActualOldOrdinaryOriginalShape432 A F)
    (site:I→Fin 4→ZMod N)(U:((Fin 4→ZMod N)×Fin 4)→SU2)
    (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ)(i:I)(k:J)(u v:Fin 3):
    let O:ActualCountableColorPath J J Read:=ActualCountableColorPath.one
    let H:=h.mul (ActualOldOrdinaryOriginalShape432.refl O)
    let G:=actualOldOrdinaryOriginalGroupedEnd432 N (A.mul O) (F.mul O) H.equiv site U readF a
    let G0:=actualOldOrdinaryOriginalGroupedEnd432 N A F h.equiv site U readF a
    G.positiveEntryMass i k u v=G0.positiveEntryMass i k u v:=by
  dsimp only []
  unfold ActualCountableColorPath.positiveEntryMass
  let O:ActualCountableColorPath J J Read:=ActualCountableColorPath.one
  let G:=actualOldOrdinaryOriginalGroupedEnd432 N (A.mul O) (F.mul O) (h.mul (ActualOldOrdinaryOriginalShape432.refl O)).equiv site U readF a
  let G0:=actualOldOrdinaryOriginalGroupedEnd432 N A F h.equiv site U readF a
  change (∑'p:(Σ j:J,A.Path i j×Unit),G.pricedEntry i k p u v)=(∑'p:A.Path i k,G0.pricedEntry i k p u v)
  rw [ENNReal.tsum_sigma']
  calc
    _=∑'j:J,if j=k then (∑'p:A.Path i k,
      (actualOldOrdinaryOriginalGroupedEnd432 N A F h.equiv site U readF a).pricedEntry i k p u v) else 0:=by
      apply tsum_congr
      intro j
      change (∑'p:A.Path i j×Unit,G.pricedEntry i k ⟨j,p⟩ u v)=_
      rw [←(Equiv.prodUnique (A.Path i j) Unit).symm.tsum_eq]
      change (∑'p:A.Path i j,G.pricedEntry i k ⟨j,(p,())⟩ u v)=_
      by_cases hj:j=k
      · subst j
        simp only [if_pos rfl]
        apply tsum_congr
        intro p
        simpa using actualOldOrdinaryOriginalGroupedRightOnePriced432 N A F h site U readF a i k k p u v
      · simp only [if_neg hj]
        calc
          _=∑'p:A.Path i j,(0:ℝ≥0∞):=by
            apply tsum_congr
            intro p
            simpa [hj] using actualOldOrdinaryOriginalGroupedRightOnePriced432 N A F h site U readF a i j k p u v
          _=0:=by simp
    _=_:=by simp [G0]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalGroupedRightOnePriced432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalGroupedRightOneMass432
