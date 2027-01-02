import ActualOldOrdinaryOriginalStructuralShape432
import ActualOldOrdinaryOriginalBandProjectionBank432
import ActualOldOrdinaryOriginalContourCorrectorBank432
/-! Literal variable box, physical sign transport/grouped E and
corrector leaf shapes at two genuine field evaluations. Actual
binomial disjoint degree shapes composed, not full whnf normalization. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators
set_option maxHeartbeats 1200000
attribute [local instance] Classical.propDecidable
variable {Read:Type}

def actualOldOrdinaryOriginalColumnShape432(N M L m:ℕ)(U V:((Fin 4→ZMod N)×Fin 4)→SU2)
    (cut:Fin 4→ZMod N)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ):
    ActualOldOrdinaryOriginalShape432 (actualOldOrdinaryOriginalVariableColumnBank432 N M L m U cut readF a)
      (actualOldOrdinaryOriginalVariableColumnBank432 N M L m V cut readF a) where
  equiv _ _:=Equiv.refl _
  lift_eq _ _ _:=rfl
  reads_eq _ _ _:=rfl
  weight_eq _ _ _:=rfl

def actualOldOrdinaryOriginalBandTransportShape432(N:ℕ)(steps:List ActualOrdinaryHistoryStep)(U V:((Fin 4→ZMod N)×Fin 4)→SU2)
    (cut:Fin 4→ZMod N)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    ActualOldOrdinaryOriginalShape432 (actualOldOrdinaryOriginalBandTransportBank432 N steps U cut readF stride a)
      (actualOldOrdinaryOriginalBandTransportBank432 N steps V cut readF stride a) where
  equiv _ _:=Equiv.refl _
  lift_eq _ _ _:=rfl
  reads_eq _ _ _:=rfl
  weight_eq _ _ _:=rfl

def actualOldOrdinaryOriginalBandErrorShape432(N:ℕ)(steps:List ActualOrdinaryHistoryStep)(U V:((Fin 4→ZMod N)×Fin 4)→SU2)
    (cut:Fin 4→ZMod N)(η K:ℝ)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    ActualOldOrdinaryOriginalShape432 (actualOldOrdinaryOriginalBandErrorBank432 N steps U cut η K readF stride a)
      (actualOldOrdinaryOriginalBandErrorBank432 N steps V cut η K readF stride a) where
  equiv _ _:=Equiv.refl _
  lift_eq _ _ _:=rfl
  reads_eq _ _ _:=rfl
  weight_eq _ _ _:=rfl

def actualOldOrdinaryOriginalBandProjectionShape432(N:ℕ)(steps:List ActualOrdinaryHistoryStep)(U V:((Fin 4→ZMod N)×Fin 4)→SU2)
    (cut:Fin 4→ZMod N)(η K:ℝ)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    ActualOldOrdinaryOriginalShape432 (actualOldOrdinaryOriginalBandProjectionBank432 N steps U cut η K readF stride a)
      (actualOldOrdinaryOriginalBandProjectionBank432 N steps V cut η K readF stride a):=by
  let hA:=actualOldOrdinaryOriginalBandTransportShape432 N steps U V cut readF stride a
  let hE:=actualOldOrdinaryOriginalBandErrorShape432 N steps U V cut η K readF stride a
  unfold actualOldOrdinaryOriginalBandProjectionBank432
  exact (((ActualOldOrdinaryOriginalShape432.refl ActualCountableColorPath.one).add
    (hA.mul (ActualOldOrdinaryOriginalShape432.series (hE.pow) actualOldOrdinaryOriginalBandBinomial432 actualOldOrdinaryOriginalBandBinomial432))).scale (1/2) (1/2))

def actualOldOrdinaryOriginalCorrectorShape432(N M:ℕ)(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep)(ζ:ℂ)
    (U V:((Fin 4→ZMod N)×Fin 4)→SU2)(cut:Fin 4→ZMod N)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ):
    ActualOldOrdinaryOriginalShape432 (actualOldOrdinaryOriginalContourCorrectorBank432 N M s tail ζ U cut readF a)
      (actualOldOrdinaryOriginalContourCorrectorBank432 N M s tail ζ V cut readF a) where
  equiv _ _:=Equiv.refl _
  lift_eq _ _ _:=rfl
  reads_eq _ _ _:=rfl
  weight_eq _ _ _:=rfl
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalColumnShape432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalBandTransportShape432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalBandErrorShape432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalBandProjectionShape432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalCorrectorShape432
