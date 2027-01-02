import ActualOldOrdinaryOriginalBandPathPrice432
/-! Actual complete transport/error positive row and column
mass at fixed scalar Fourier rate, no physical period factor.
Endpoint uniqueness pays exactly 4 spin × 3 color; all orders,
two displacements and intermediate spin remain in F. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators ENNReal
set_option maxHeartbeats 1800000
attribute [local instance] Classical.propDecidable
theorem actualOldOrdinaryOriginalBandTransportMass432{Read:Type}(N:ℕ)[NeZero N](steps:List ActualOrdinaryHistoryStep)
    (U:((Fin 4→ZMod N)×Fin 4)→SU2)(cut:Fin 4→ZMod N)
    (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(stride:ℕ)(a B σ:ℝ)
    (ha:0≤a)(hB:0≤B)(hσ:0<σ)(hstride:a*stride≤σ/2)
    (hF:∀d i j,‖actualOldOrdinaryHistorySignFourier432 steps d i j‖≤B*Real.exp (-σ*(actualOrdinaryEllCoverLength432 d:ℝ)))
    (x:ActualOldOrdinaryOriginalNativeSpin432 N)(c:Fin 3):
    let A:=actualOldOrdinaryOriginalBandTransportBank432 N steps U cut readF stride a
    let P:=12*(∑'p:ActualOldOrdinaryBandPath432,ENNReal.ofReal (actualOldOrdinaryBandTransportEnvelope432 B σ p))
    A.positiveRowMass x c≤P ∧ A.positiveColumnMass x c≤P:=by
  let A:=actualOldOrdinaryOriginalBandTransportBank432 N steps U cut readF stride a
  let F:=fun p:ActualOldOrdinaryBandPath432=>ENNReal.ofReal (actualOldOrdinaryBandTransportEnvelope432 B σ p)
  constructor
  · change (∑'y:ActualOldOrdinaryOriginalNativeSpin432 N,∑'e:Fin 3,∑'p:ActualOldOrdinaryBandPath432,A.pricedEntry x y p c e)≤12*(∑'p,F p)
    apply actualOldOrdinaryBandEndpointMassRow432 _ (fun p=>actualOldOrdinaryOriginalRouteEnd432 N x.1 (actualOldOrdinaryOriginalBandOrderedRoute432 p)) F
    intro y p e
    simpa [eq_comm] using actualOldOrdinaryOriginalBandTransportPathPrice432 N steps U cut readF stride a B σ ha hB hσ hstride hF x y p c e
  · change (∑'y:ActualOldOrdinaryOriginalNativeSpin432 N,∑'e:Fin 3,∑'p:ActualOldOrdinaryBandPath432,A.pricedEntry y x p e c)≤12*(∑'p,F p)
    apply actualOldOrdinaryBandEndpointMassRow432 _ (fun p i=>x.1 i-(p.1 i:ZMod N)) F
    intro y p e
    have h:=actualOldOrdinaryOriginalBandTransportPathPrice432 N steps U cut readF stride a B σ ha hB hσ hstride hF y x p e c
    apply h.trans
    split_ifs with h1 h2
    · rfl
    · exfalso
      apply h2
      funext i
      have hh:=congrFun h1 i
      rw [actualOldOrdinaryOriginalBandOrderedEndpoint432] at hh
      exact eq_sub_of_add_eq hh
    · exact bot_le
    · rfl

theorem actualOldOrdinaryOriginalBandErrorMass432{Read:Type}(N:ℕ)[NeZero N](steps:List ActualOrdinaryHistoryStep)
    (U:((Fin 4→ZMod N)×Fin 4)→SU2)(cut:Fin 4→ZMod N)
    (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(stride:ℕ)(a B σ η K:ℝ)
    (ha:0≤a)(hB:0≤B)(hσ:0<σ)(hη:0<η)(hK:0<K)(hstride:2*a*stride≤σ/2)
    (hF:∀d i j,‖actualOldOrdinaryHistorySignFourier432 steps d i j‖≤B*Real.exp (-σ*(actualOrdinaryEllCoverLength432 d:ℝ)))
    (x:ActualOldOrdinaryOriginalNativeSpin432 N)(c:Fin 3):
    let A:=actualOldOrdinaryOriginalBandErrorBank432 N steps U cut η K readF stride a
    let P:=12*(∑'p:ActualOldOrdinaryTwoBandPaths432×Fin 4,ENNReal.ofReal (actualOldOrdinaryBandErrorEnvelope432 B σ η K p))
    A.positiveRowMass x c≤P ∧ A.positiveColumnMass x c≤P:=by
  let A:=actualOldOrdinaryOriginalBandErrorBank432 N steps U cut η K readF stride a
  let F:=fun p:ActualOldOrdinaryTwoBandPaths432×Fin 4=>ENNReal.ofReal (actualOldOrdinaryBandErrorEnvelope432 B σ η K p)
  constructor
  · change (∑'y:ActualOldOrdinaryOriginalNativeSpin432 N,∑'e:Fin 3,∑'p:ActualOldOrdinaryTwoBandPaths432×Fin 4,A.pricedEntry x y p c e)≤12*(∑'p,F p)
    apply actualOldOrdinaryBandEndpointMassRow432 _ (fun p=>actualOldOrdinaryOriginalRouteEnd432 N x.1 (actualOldOrdinaryBandJoinedRoute432 p.1)) F
    intro y p e
    simpa [eq_comm] using actualOldOrdinaryOriginalBandErrorPathPrice432 N steps U cut readF stride a B σ η K ha hB hσ hη hK hstride hF x y p c e
  · change (∑'y:ActualOldOrdinaryOriginalNativeSpin432 N,∑'e:Fin 3,∑'p:ActualOldOrdinaryTwoBandPaths432×Fin 4,A.pricedEntry y x p e c)≤12*(∑'p,F p)
    apply actualOldOrdinaryBandEndpointMassRow432 _ (fun p i=>x.1 i-(actualOldOrdinaryBandTotalLift432 p.1 i:ZMod N)) F
    intro y p e
    have h:=actualOldOrdinaryOriginalBandErrorPathPrice432 N steps U cut readF stride a B σ η K ha hB hσ hη hK hstride hF y x p e c
    apply h.trans
    split_ifs with h1 h2
    · rfl
    · exfalso
      apply h2
      funext i
      have hh:=congrFun h1 i
      rw [actualOldOrdinaryBandJoinedEndpoint432] at hh
      exact eq_sub_of_add_eq hh
    · exact bot_le
    · rfl
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalBandTransportMass432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalBandErrorMass432
