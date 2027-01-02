import ActualOldOrdinaryOriginalRatePair432
import ActualOldOrdinaryOriginalPairedFlatScalar432
import ActualOldOrdinaryOriginalLeafReserve432
/-! Actual original variable S, incoming P, outgoing H and mixed
corrector A at every rate. Literal original fields/cut/reads,
scalar flat branch and physical endpoint all supplied by native
source. Prior stationary Gin remains its actual chronological
record, not a fitted replacement. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators
set_option maxHeartbeats 1400000
attribute [local instance] Classical.propDecidable
variable {N M:ℕ}[NeZero N][NeZero M]{Read:Type}

def actualOldOrdinaryOriginalColumnRatePair432(L m:ℕ)
    (U:((Fin 4→ZMod N)×Fin 4)→SU2)(cut:Fin 4→ZMod N)
    (readF:((Fin 4→ZMod N)×Fin 4)→List Read):
    ActualOldOrdinaryOriginalRatePair432
       (fun x:ActualOldOrdinaryOriginalNativeSpin432 N=>x.1)
       (fun y:ActualOldOrdinaryOriginalNativeSpin432 M=>actualOldOrdinaryOriginalSmoothRoot432 N M L y.1) Read where
  raw a:=actualOldOrdinaryOriginalVariableColumnBank432 N M L m U cut readF a
  flat a:=actualOldOrdinaryOriginalVariableColumnBank432 N M L m (fun _=>1) cut readF a
  shape a:=actualOldOrdinaryOriginalColumnShape432 N M L m U (fun _=>1) cut readF a
  rawReserve a ha:=actualOldOrdinaryOriginalColumnReserve432 N M L m U cut readF a ha
  flatReserve a ha:=actualOldOrdinaryOriginalColumnReserve432 N M L m (fun _=>1) cut readF a ha
  rawEnd a:=actualOldOrdinaryOriginalVariableColumnEndpoint432 N M L m U cut readF a
  flatEnd a:=actualOldOrdinaryOriginalVariableColumnEndpoint432 N M L m (fun _=>1) cut readF a
  flatScalar a:=actualOldOrdinaryOriginalVariableColumnFlat432 N M L m cut readF a

def actualOldOrdinaryOriginalIncomingRatePair432(steps:List ActualOrdinaryHistoryStep)
    (U:((Fin 4→ZMod N)×Fin 4)→SU2)(cut:Fin 4→ZMod N)
    (η K:ℝ)(readF:((Fin 4→ZMod N)×Fin 4)→List Read):
    ActualOldOrdinaryOriginalRatePair432
      (fun x:ActualOldOrdinaryOriginalNativeSpin432 N=>x.1)
      (fun y:ActualOldOrdinaryOriginalNativeSpin432 N=>y.1) Read where
  raw a:=actualOldOrdinaryOriginalBandProjectionBank432 N steps U cut η K readF 1 a
  flat a:=actualOldOrdinaryOriginalBandProjectionBank432 N steps (fun _=>1) cut η K readF 1 a
  shape a:=actualOldOrdinaryOriginalBandProjectionShape432 N steps U (fun _=>1) cut η K readF 1 a
  rawReserve a ha:=actualOldOrdinaryOriginalBandProjectionReserve432 N steps U cut η K readF 1 a ha
  flatReserve a ha:=actualOldOrdinaryOriginalBandProjectionReserve432 N steps (fun _=>1) cut η K readF 1 a ha
  rawEnd a:=actualOldOrdinaryOriginalBandProjectionEndpoint432 N steps U cut η K readF a
  flatEnd a:=actualOldOrdinaryOriginalBandProjectionEndpoint432 N steps (fun _=>1) cut η K readF a
  flatScalar a:=actualOldOrdinaryOriginalBandProjectionFlat432 N steps cut η K readF 1 a

def actualOldOrdinaryOriginalOutgoingRatePair432(L:ℕ)(hNM:N=L*M)(steps:List ActualOrdinaryHistoryStep)
    (U:((Fin 4→ZMod M)×Fin 4)→SU2)(cut:Fin 4→ZMod M)
    (η K:ℝ)(readC:((Fin 4→ZMod M)×Fin 4)→List Read):
    ActualOldOrdinaryOriginalRatePair432
      (fun x:ActualOldOrdinaryOriginalNativeSpin432 M=>actualOldOrdinaryOriginalSmoothRoot432 N M L x.1)
      (fun y:ActualOldOrdinaryOriginalNativeSpin432 M=>actualOldOrdinaryOriginalSmoothRoot432 N M L y.1) Read where
  raw a:=actualOldOrdinaryOriginalBandProjectionBank432 M steps U cut η K readC L a
  flat a:=actualOldOrdinaryOriginalBandProjectionBank432 M steps (fun _=>1) cut η K readC L a
  shape a:=actualOldOrdinaryOriginalBandProjectionShape432 M steps U (fun _=>1) cut η K readC L a
  rawReserve a ha:=actualOldOrdinaryOriginalBandProjectionReserve432 M steps U cut η K readC L a ha
  flatReserve a ha:=actualOldOrdinaryOriginalBandProjectionReserve432 M steps (fun _=>1) cut η K readC L a ha
  rawEnd a:=actualOldOrdinaryOriginalBandCoarseProjectionEndpoint432 N M L hNM steps U cut η K readC a
  flatEnd a:=actualOldOrdinaryOriginalBandCoarseProjectionEndpoint432 N M L hNM steps (fun _=>1) cut η K readC a
  flatScalar a:=actualOldOrdinaryOriginalBandProjectionFlat432 M steps cut η K readC L a

def actualOldOrdinaryOriginalCorrectorRatePair432(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep)(ζ:ℂ)
    (U:((Fin 4→ZMod N)×Fin 4)→SU2)(cut:Fin 4→ZMod N)
    (readF:((Fin 4→ZMod N)×Fin 4)→List Read):
    ActualOldOrdinaryOriginalRatePair432
      (actualOldOrdinaryOriginalContourFineSite432 N M s.L)
      (actualOldOrdinaryOriginalContourFineSite432 N M s.L) Read where
  raw a:=actualOldOrdinaryOriginalContourCorrectorBank432 N M s tail ζ U cut readF a
  flat a:=actualOldOrdinaryOriginalContourCorrectorBank432 N M s tail ζ (fun _=>1) cut readF a
  shape a:=actualOldOrdinaryOriginalCorrectorShape432 N M s tail ζ U (fun _=>1) cut readF a
  rawReserve a ha:=actualOldOrdinaryOriginalCorrectorReserve432 N M s tail ζ U cut readF a ha
  flatReserve a ha:=actualOldOrdinaryOriginalCorrectorReserve432 N M s tail ζ (fun _=>1) cut readF a ha
  rawEnd a:=actualOldOrdinaryOriginalCorrectorEndpointSupport432 N M s tail ζ U cut readF a
  flatEnd a:=actualOldOrdinaryOriginalCorrectorEndpointSupport432 N M s tail ζ (fun _=>1) cut readF a
  flatScalar a:=actualOldOrdinaryOriginalCorrectorFlat432 s tail ζ cut readF a

def actualOldOrdinaryOriginalGinRatePair432
    (Gin:ℝ→ActualOldOrdinaryOriginalFineBank432 N Read)
    (rGin:∀a,0≤a→ActualOldOrdinaryOriginalPathReserve432 a (Gin a) (Gin (2*a)))
    (hGin:∀a,actualOldOrdinaryPathEndpointSupport432 (Gin a) Prod.fst Prod.fst):
    ActualOldOrdinaryOriginalRatePair432
      (fun x:ActualOldOrdinaryOriginalNativeSpin432 N=>x.1)
      (fun y:ActualOldOrdinaryOriginalNativeSpin432 N=>y.1) Read where
  raw:=Gin
  flat a:=(Gin a).scale 0
  shape a:=⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl,fun _ _ _=>rfl,fun _ _ _=>rfl⟩
  rawReserve:=rGin
  flatReserve a ha:=(rGin a ha).scale 0
  rawEnd:=hGin
  flatEnd a:=actualOldOrdinaryPathEndpointScale432 _ Prod.fst Prod.fst (hGin a) 0
  flatScalar a:=actualOldOrdinaryOriginalScaleZeroFlat432 (Gin a)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalColumnRatePair432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalIncomingRatePair432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalOutgoingRatePair432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalCorrectorRatePair432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalGinRatePair432
