import ActualOldOrdinaryOriginalPathReserve432
import ActualOldOrdinaryOriginalBandPathPrice432
import ActualOldOrdinaryOriginalContourCorrectorBank432
/-! True old primitive path rates. Doubling a exactly pays one
canonical route at a, with literal same coefficient/read/lift
and original raw positive exponential weight. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators
set_option maxHeartbeats 1200000
attribute [local instance] Classical.propDecidable
variable {Read:Type}

theorem actualOldOrdinaryReserveLiftScale432(k:ℕ)(z:LiftVector):
    actualOldOrdinaryReserveLiftLength432 (fun i=>(k:ℤ)*z i)=(k:ℝ)*actualOldOrdinaryReserveLiftLength432 z:=by
  unfold actualOldOrdinaryReserveLiftLength432 actualOrdinaryEllCoverLength432
  simp only [Int.natAbs_mul,Int.natAbs_natCast,Finset.mul_sum,Nat.cast_sum,Nat.cast_mul]

theorem actualOldOrdinaryReserveExp432(a x y:ℝ)(ha:0≤a)(h:x≤y):
    Real.exp (a*y)*Real.exp (a*x)≤Real.exp ((2*a)*y):=by
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left h ha]

def actualOldOrdinaryOriginalColumnReserve432(N M L m:ℕ)(U:((Fin 4→ZMod N)×Fin 4)→SU2)
    (cut:Fin 4→ZMod N)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ)(ha:0≤a):
    ActualOldOrdinaryOriginalPathReserve432 a (actualOldOrdinaryOriginalVariableColumnBank432 N M L m U cut readF a)
      (actualOldOrdinaryOriginalVariableColumnBank432 N M L m U cut readF (2*a)) where
  equiv _ _:=Equiv.refl _
  coeff_eq _ _ _:=rfl
  lift_eq _ _ _:=rfl
  reads_eq _ _ _:=rfl
  reserve i j p:=by
    change Real.exp (a*(actualOldOrdinaryOriginalVariableColumnRoute432 L m p).length)*
      Real.exp (a*actualOldOrdinaryReserveLiftLength432 (actualFirstVariableOffset L m p.1))≤
        Real.exp ((2*a)*(actualOldOrdinaryOriginalVariableColumnRoute432 L m p).length)
    apply actualOldOrdinaryReserveExp432 _ _ _ ha
    unfold actualOldOrdinaryOriginalVariableColumnRoute432 actualOldOrdinaryReserveLiftLength432 actualOrdinaryEllCoverLength432
    rw [actualOldNativeOrderedLiftLength432] <;> rfl

def actualOldOrdinaryOriginalBandTransportReserve432(N:ℕ)(steps:List ActualOrdinaryHistoryStep)(U:((Fin 4→ZMod N)×Fin 4)→SU2)
    (cut:Fin 4→ZMod N)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(stride:ℕ)(a:ℝ)(ha:0≤a):
    ActualOldOrdinaryOriginalPathReserve432 a (actualOldOrdinaryOriginalBandTransportBank432 N steps U cut readF stride a)
      (actualOldOrdinaryOriginalBandTransportBank432 N steps U cut readF stride (2*a)) where
  equiv _ _:=Equiv.refl _
  coeff_eq _ _ _:=rfl
  lift_eq _ _ _:=rfl
  reads_eq _ _ _:=rfl
  reserve i j p:=by
    change Real.exp (a*stride*(actualOldOrdinaryOriginalBandOrderedRoute432 p).length)*
      Real.exp (a*actualOldOrdinaryReserveLiftLength432 (fun μ=>(stride:ℤ)*p.1 μ))≤
        Real.exp ((2*a)*stride*(actualOldOrdinaryOriginalBandOrderedRoute432 p).length)
    rw [actualOldOrdinaryReserveLiftScale432,actualOldOrdinaryOriginalBandOrderedLength432]
    rw [mul_assoc a, mul_assoc (2*a)]
    exact actualOldOrdinaryReserveExp432 _ _ _ ha le_rfl

def actualOldOrdinaryOriginalBandErrorReserve432(N:ℕ)(steps:List ActualOrdinaryHistoryStep)(U:((Fin 4→ZMod N)×Fin 4)→SU2)
    (cut:Fin 4→ZMod N)(η K:ℝ)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(stride:ℕ)(a:ℝ)(ha:0≤a):
    ActualOldOrdinaryOriginalPathReserve432 a (actualOldOrdinaryOriginalBandErrorBank432 N steps U cut η K readF stride a)
      (actualOldOrdinaryOriginalBandErrorBank432 N steps U cut η K readF stride (2*a)) where
  equiv _ _:=Equiv.refl _
  coeff_eq _ _ _:=rfl
  lift_eq _ _ _:=rfl
  reads_eq _ _ _:=rfl
  reserve i j p:=by
    change Real.exp (a*stride*((actualOldOrdinaryBandJoinedRoute432 p.1).length+(actualOldOrdinaryBandComparisonRoute432 p.1).length))*
      Real.exp (a*actualOldOrdinaryReserveLiftLength432 (fun μ=>(stride:ℤ)*actualOldOrdinaryBandTotalLift432 p.1 μ))≤
        Real.exp ((2*a)*stride*((actualOldOrdinaryBandJoinedRoute432 p.1).length+(actualOldOrdinaryBandComparisonRoute432 p.1).length))
    rw [actualOldOrdinaryReserveLiftScale432,mul_assoc a,mul_assoc (2*a)]
    apply actualOldOrdinaryReserveExp432 _ _ _ ha
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change (actualOrdinaryEllCoverLength432 (actualOldOrdinaryBandTotalLift432 p.1):ℝ)≤_
    have h:actualOrdinaryEllCoverLength432 (actualOldOrdinaryBandTotalLift432 p.1)=(actualOldOrdinaryBandComparisonRoute432 p.1).length:=by rw [actualOldOrdinaryBandComparisonRoute432,canonicalRoute_length]; rfl
    rw [h]
    exact le_add_of_nonneg_left (by positivity)

def actualOldOrdinaryOriginalBandProjectionReserve432(N:ℕ)(steps:List ActualOrdinaryHistoryStep)(U:((Fin 4→ZMod N)×Fin 4)→SU2)
    (cut:Fin 4→ZMod N)(η K:ℝ)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(stride:ℕ)(a:ℝ)(ha:0≤a):
    ActualOldOrdinaryOriginalPathReserve432 a (actualOldOrdinaryOriginalBandProjectionBank432 N steps U cut η K readF stride a)
      (actualOldOrdinaryOriginalBandProjectionBank432 N steps U cut η K readF stride (2*a)):=by
  let hA:=actualOldOrdinaryOriginalBandTransportReserve432 N steps U cut readF stride a ha
  let hE:=actualOldOrdinaryOriginalBandErrorReserve432 N steps U cut η K readF stride a ha
  unfold actualOldOrdinaryOriginalBandProjectionBank432
  exact ((ActualOldOrdinaryOriginalPathReserve432.one a).add
    (hA.mul ha (ActualOldOrdinaryOriginalPathReserve432.series (hE.pow ha) actualOldOrdinaryOriginalBandBinomial432))).scale (1/2)

def actualOldOrdinaryOriginalCorrectorReserve432(N M:ℕ)(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep)(ζ:ℂ)
    (U:((Fin 4→ZMod N)×Fin 4)→SU2)(cut:Fin 4→ZMod N)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ)(ha:0≤a):
    ActualOldOrdinaryOriginalPathReserve432 a (actualOldOrdinaryOriginalContourCorrectorBank432 N M s tail ζ U cut readF a)
      (actualOldOrdinaryOriginalContourCorrectorBank432 N M s tail ζ U cut readF (2*a)) where
  equiv _ _:=Equiv.refl _
  coeff_eq _ _ _:=rfl
  lift_eq _ _ _:=rfl
  reads_eq _ _ _:=rfl
  reserve i j p:=by
    let z:=actualOldOrdinaryOriginalContourLift432 N M s.L s.hL i j p
    change Real.exp (a*(canonicalRoute z).length)*Real.exp (a*actualOldOrdinaryReserveLiftLength432 z)≤
      Real.exp ((2*a)*(canonicalRoute z).length)
    apply actualOldOrdinaryReserveExp432 _ _ _ ha
    unfold actualOldOrdinaryReserveLiftLength432 actualOrdinaryEllCoverLength432
    rw [canonicalRoute_length] <;> rfl
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryReserveLiftScale432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalColumnReserve432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalBandTransportReserve432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalBandErrorReserve432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalBandProjectionReserve432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalCorrectorReserve432
