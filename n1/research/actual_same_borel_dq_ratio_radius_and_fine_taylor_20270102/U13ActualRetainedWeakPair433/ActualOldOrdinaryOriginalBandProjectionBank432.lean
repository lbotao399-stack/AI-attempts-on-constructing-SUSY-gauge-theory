import ActualOldOrdinaryOriginalBandCappedDifference432
/-! Same original countable band projection extension
1/2 (1+A∑_k choose(-1/2,k) E^k), E genuine complete
grouped capped color transport difference with intermediate spin
and both ordered/canonical reads, original 24^-2 and stride. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators
set_option maxHeartbeats 1400000
def actualOldOrdinaryOriginalBandErrorBank432{Read:Type}(N:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (U:((Fin 4→ZMod N)×Fin 4)→SU2)(cut:Fin 4→ZMod N)(η K:ℝ)
    (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    ActualCountableColorPath (ActualOldOrdinaryOriginalNativeSpin432 N) (ActualOldOrdinaryOriginalNativeSpin432 N) Read where
  Path _ _:=ActualOldOrdinaryTwoBandPaths432×Fin 4
  coeff x y p:=
    if actualOldOrdinaryOriginalRouteEnd432 N x.1 (actualOldOrdinaryBandJoinedRoute432 p.1)=y.1 then
      (actualOldOrdinaryHistorySignFourier432 steps p.1.1.1 x.2 p.2*
        actualOldOrdinaryHistorySignFourier432 steps p.1.2.1 p.2 y.2/(24:ℂ)^2*
        actualOldOrdinaryOriginalPathAP432 N cut x.1 (actualOldOrdinaryBandJoinedRoute432 p.1))•
        actualOldOrdinaryBandCappedDifference432 N U x.1 η K p.1
    else 0
  lift _ _ p:=fun μ=>(stride:ℤ)*actualOldOrdinaryBandTotalLift432 p.1 μ
  reads x _ p:=((actualOldOrdinaryOriginalReadList432 N x.1 (actualOldOrdinaryBandJoinedRoute432 p.1))++
    (actualOldOrdinaryOriginalReadList432 N x.1 (actualOldOrdinaryBandComparisonRoute432 p.1))).flatMap readF
  weight _ _ p:=Real.exp (a*stride*((actualOldOrdinaryBandJoinedRoute432 p.1).length+
    (actualOldOrdinaryBandComparisonRoute432 p.1).length))
  weight_nonneg _ _ _:=(Real.exp_pos _).le
def actualOldOrdinaryOriginalBandBinomial432(k:ℕ):ℂ:=
  (-1:ℂ)^k*(Nat.choose (2*k) k:ℂ)/(4:ℂ)^k
def actualOldOrdinaryOriginalBandProjectionBank432{Read:Type}(N:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (U:((Fin 4→ZMod N)×Fin 4)→SU2)(cut:Fin 4→ZMod N)(η K:ℝ)
    (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    ActualCountableColorPath (ActualOldOrdinaryOriginalNativeSpin432 N) (ActualOldOrdinaryOriginalNativeSpin432 N) Read:=
  let A:=actualOldOrdinaryOriginalBandTransportBank432 N steps U cut readF stride a
  let E:=actualOldOrdinaryOriginalBandErrorBank432 N steps U cut η K readF stride a
  ActualCountableColorPath.scale (1/2:ℂ) (ActualCountableColorPath.add
    ActualCountableColorPath.one
    (ActualCountableColorPath.mul A
      (ActualCountableColorPath.series actualOldOrdinaryOriginalBandBinomial432
        (ActualCountableColorPath.pow E))))
theorem actualOldOrdinaryOriginalBandErrorFlat432{Read:Type}(N:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (cut:Fin 4→ZMod N)(η K:ℝ)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(stride:ℕ)(a:ℝ)
    (x y:ActualOldOrdinaryOriginalNativeSpin432 N)(p:ActualOldOrdinaryTwoBandPaths432×Fin 4):
    (actualOldOrdinaryOriginalBandErrorBank432 N steps (fun _=>1) cut η K readF stride a).coeff x y p=0:=by
  unfold actualOldOrdinaryOriginalBandErrorBank432
  dsimp only []
  simp [actualOldOrdinaryBandCappedDifferenceFlat432]
theorem actualOldOrdinaryOriginalBandProjectionFlat432{Read:Type}(N:ℕ)(steps:List ActualOrdinaryHistoryStep)
    (cut:Fin 4→ZMod N)(η K:ℝ)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    actualOldOrdinaryOriginalFlatPathScalar432
      (actualOldOrdinaryOriginalBandProjectionBank432 N steps (fun _=>1) cut η K readF stride a):=by
  unfold actualOldOrdinaryOriginalBandProjectionBank432
  apply actualOldOrdinaryOriginalFlatPathScale432
  apply actualOldOrdinaryOriginalFlatPathAdd432 _ _ actualOldOrdinaryOriginalFlatPathOne432
  apply actualOldOrdinaryOriginalFlatPathMul432 _ _ (actualOldOrdinaryOriginalBandTransportFlat432 N steps cut readF stride a)
  apply actualOldOrdinaryOriginalFlatPathSeries432
  intro k
  apply actualOldOrdinaryOriginalFlatPathPow432
  intro i j p
  exact ⟨0,by rw [actualOldOrdinaryOriginalBandErrorFlat432];simp⟩
theorem actualOldOrdinaryOriginalBandBinomialAbs432(k:ℕ):‖actualOldOrdinaryOriginalBandBinomial432 k‖≤1:=by
  unfold actualOldOrdinaryOriginalBandBinomial432
  rw [norm_div,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_natCast,norm_pow,show ‖(4:ℂ)‖=4 by norm_num]
  apply (div_le_iff₀ (by positivity)).2
  rw [one_mul]
  exact_mod_cast (show Nat.choose (2*k) k≤4^k by
    have h:=Nat.choose_le_two_pow (2*k) k
    simpa [pow_mul] using h)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalBandErrorFlat432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalBandBinomialAbs432

#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalBandProjectionFlat432
