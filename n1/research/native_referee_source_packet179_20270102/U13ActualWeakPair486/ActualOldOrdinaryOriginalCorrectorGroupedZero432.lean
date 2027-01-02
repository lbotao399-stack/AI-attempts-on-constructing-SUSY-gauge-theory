import ActualOldOrdinaryOriginalLeafShapes432
import ActualOldOrdinaryCountablePositiveLinear432
/-! The actual reference corrector is already transported along the
same canonical physical lift used in its raw-minus-flat group.
The original AP factor occurs exactly once; the group is identically
zero for every actual path at every ζ, not a weak approximation. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators ENNReal
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable
variable {Read:Type}

theorem actualOldOrdinaryOriginalCorrectorGroupedZero432(N M:ℕ)(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep)(ζ:ℂ)
    (U:((Fin 4→ZMod N)×Fin 4)→SU2)(cut:Fin 4→ZMod N)
    (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ)
    (i j:ActualOldOrdinaryPhysicalCompression432 N M)(p:LiftVector):
    let A:=actualOldOrdinaryOriginalContourCorrectorBank432 N M s tail ζ U cut readF a
    let F:=actualOldOrdinaryOriginalContourCorrectorBank432 N M s tail ζ (fun _=>1) cut readF a
    let h:=actualOldOrdinaryOriginalCorrectorShape432 N M s tail ζ U (fun _=>1) cut readF a
    let G:=actualOldOrdinaryOriginalGroupedEnd432 N A F h.equiv (actualOldOrdinaryOriginalContourFineSite432 N M s.L) U readF a
    G.coeff i j p=0:=by
  dsimp only []
  let x:=actualOldOrdinaryOriginalContourFineSite432 N M s.L i
  let route:=canonicalRoute (actualOldOrdinaryOriginalContourLift432 N M s.L s.hL i j p)
  let f:=actualOldOrdinaryHistoryContourFourier432 s tail ζ
    (actualOldOrdinaryOriginalContourCellIndex432 N M s.L s.hL i)
    (actualOldOrdinaryOriginalContourCellIndex432 N M s.L s.hL j) p*
    actualOldOrdinaryOriginalPathAP432 N cut x route
  let R:=adMatrix (actualOldOrdinaryOriginalPathTransport432 N U x route)
  change (if actualOldOrdinaryOriginalContourEndpoint432 N M s.L s.hL i j p then f•R else 0)-
    (if actualOldOrdinaryOriginalContourEndpoint432 N M s.L s.hL i j p then f•adMatrix (actualOldOrdinaryOriginalPathTransport432 N (fun _=>1) x route) else 0)*R=0
  split_ifs with h
  · rw [actualOldOrdinaryOriginalFlatPathTransport432,adjoint_one,smul_mul_assoc,Matrix.one_mul,sub_self]
  · simp

theorem actualOldOrdinaryOriginalCorrectorGroupedMassZero432(N M:ℕ)(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep)(ζ:ℂ)
    (U:((Fin 4→ZMod N)×Fin 4)→SU2)(cut:Fin 4→ZMod N)
    (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ)
    (i j:ActualOldOrdinaryPhysicalCompression432 N M)(c e:Fin 3):
    let A:=actualOldOrdinaryOriginalContourCorrectorBank432 N M s tail ζ U cut readF a
    let F:=actualOldOrdinaryOriginalContourCorrectorBank432 N M s tail ζ (fun _=>1) cut readF a
    let h:=actualOldOrdinaryOriginalCorrectorShape432 N M s tail ζ U (fun _=>1) cut readF a
    let G:=actualOldOrdinaryOriginalGroupedEnd432 N A F h.equiv (actualOldOrdinaryOriginalContourFineSite432 N M s.L) U readF a
    G.positiveRowMass i c=0 ∧ G.positiveColumnMass j e=0:=by
  dsimp only []
  simp [ActualCountableColorPath.positiveRowMass,ActualCountableColorPath.positiveColumnMass,
    ActualCountableColorPath.positiveEntryMass,ActualCountableColorPath.pricedEntry,actualOldOrdinaryOriginalCorrectorGroupedZero432]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalCorrectorGroupedZero432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalCorrectorGroupedMassZero432
