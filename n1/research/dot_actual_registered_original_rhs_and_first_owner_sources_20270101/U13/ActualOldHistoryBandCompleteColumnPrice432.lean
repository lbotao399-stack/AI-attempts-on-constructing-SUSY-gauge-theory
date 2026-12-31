import ActualOldHistoryBandCompleteRowPrice432

/-! Actual full positive COLUMN envelope and analytic scalar
path price, same original lifted route and one-source proof.
The physical common entry bound is the SAME chart-independent
per-path majorant, not an independently selected column. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
noncomputable section
variable {N:ℕ+}{Read:Type}
variable (hs:List ActualSmoothOccupiedStep)(U:Paper.GaugeField N)(cut:Paper.Lattice N)
variable (r:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ)
variable (η K:ℝ)(hη:0<η)(hK:0<K)
variable (F:LiftVector→ℝ)(hF:∀z,0≤F z)
variable (hFourier:∀z α β,‖actualOldHistoryBandFourier432 hs z α β‖≤F z)
local notation "T"=>actualOldHistoryBandTransportBank432 hs U cut r stride a
local notation "E"=>actualOldHistoryBandErrorBank432 hs U cut η K r stride a

theorem actualOldHistoryTransportWeightedEnvelopeColumnEq432(j:SpinSite N)(p:ActualOccupiedFourierPath):
    (∑i:SpinSite N,actualOldHistoryBandTransportEnvelope432 F i j p*(T).weight i j p)=
      actualOldHistoryTransportScalarPathPrice432 stride a F p:=by
  classical
  obtain ⟨src,hsrc,huni⟩:=actualOldHistoryRouteEndSourceUnique432 j.1 (actualOccupiedOrderedRoute p.1 p.2)
  have he:∀x:Paper.Lattice N,actualOccupiedPaperRouteEnd x (actualOccupiedOrderedRoute p.1 p.2)=j.1↔x=src:=
    fun x=>⟨huni x,fun h=>h ▸ hsrc⟩
  unfold actualOldHistoryBandTransportEnvelope432 actualOldHistoryTransportScalarPathPrice432
  simp only [actualOldHistoryBandTransportBank432,he,←Finset.sum_mul]
  rw [Fintype.sum_prod_type]
  simp [mul_assoc]

theorem actualOldHistoryErrorWeightedEnvelopeColumnEq432(j:SpinSite N)(p:ActualOccupiedTwoBandPaths×Fin 4):
    (∑i:SpinSite N,actualOldHistoryBandErrorEnvelope432 η K F i j p*(E).weight i j p)=
      actualOldHistoryErrorScalarPathPrice432 stride a η K F p:=by
  classical
  obtain ⟨src,hsrc,huni⟩:=actualOldHistoryRouteEndSourceUnique432 j.1 (actualBandJoinedRoute p.1)
  have he:∀x:Paper.Lattice N,actualOccupiedPaperRouteEnd x (actualBandJoinedRoute p.1)=j.1↔x=src:=
    fun x=>⟨huni x,fun h=>h ▸ hsrc⟩
  unfold actualOldHistoryBandErrorEnvelope432 actualOldHistoryErrorScalarPathPrice432
  simp only [actualOldHistoryBandErrorBank432,he,←Finset.sum_mul]
  rw [Fintype.sum_prod_type]
  simp [mul_assoc]

theorem actualOldHistoryTransportCompleteColumnPrice432(j:SpinSite N)(c d:Fin 3)(B:ℝ)
    (hAP:∀x p,‖actualOccupiedPaperAP cut x (actualOccupiedOrderedRoute p.1 p.2)‖=1)
    (hAd:∀x p,‖Paper.adjoint (actualOccupiedPaperTransport U x
      (actualOccupiedOrderedRoute p.1 p.2)) c d‖≤1)
    (hS:Summable(actualOldHistoryTransportScalarPathPrice432 stride a F))
    (hBudget:(∑'p,actualOldHistoryTransportScalarPathPrice432 stride a F p)≤B):
    Summable(fun p:ActualOccupiedFourierPath=>∑i:SpinSite N,‖(T).coeff i j p c d‖*(T).weight i j p)∧
      (∑'p:ActualOccupiedFourierPath,∑i:SpinSite N,‖(T).coeff i j p c d‖*(T).weight i j p)≤B:=by
  have h0:∀p:ActualOccupiedFourierPath,0≤∑i:SpinSite N,‖(T).coeff i j p c d‖*(T).weight i j p:=
    fun p=>Finset.sum_nonneg(fun i _=>mul_nonneg (norm_nonneg _) ((T).weight_nonneg i j p))
  have hb:∀p:ActualOccupiedFourierPath,
      (∑i:SpinSite N,‖(T).coeff i j p c d‖*(T).weight i j p)≤
      actualOldHistoryTransportScalarPathPrice432 stride a F p:=by
    intro p
    rw [←actualOldHistoryTransportWeightedEnvelopeColumnEq432 hs U cut r stride a F j p]
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right
      (actualOldHistoryBandTransportEnvelope_bound432 hs cut r stride a F hFourier U i j p c d
        (hAP i.1 p) (hAd i.1 p)) ((T).weight_nonneg i j p)
  have hT:=Summable.of_nonneg_of_le h0 hb hS
  exact ⟨hT,(hT.tsum_le_tsum hb hS).trans hBudget⟩

theorem actualOldHistoryErrorCompleteColumnPrice432(j:SpinSite N)(c d:Fin 3)(B:ℝ)
    (hAP:∀x p,‖actualOccupiedPaperAP cut x (actualBandJoinedRoute p.1)‖=1)
    (hS:Summable(actualOldHistoryErrorScalarPathPrice432 stride a η K F))
    (hBudget:(∑'p,actualOldHistoryErrorScalarPathPrice432 stride a η K F p)≤B):
    Summable(fun p:ActualOccupiedTwoBandPaths×Fin 4=>∑i:SpinSite N,‖(E).coeff i j p c d‖*(E).weight i j p)∧
      (∑'p:ActualOccupiedTwoBandPaths×Fin 4,∑i:SpinSite N,‖(E).coeff i j p c d‖*(E).weight i j p)≤B:=by
  have h0:∀p:ActualOccupiedTwoBandPaths×Fin 4,0≤∑i:SpinSite N,‖(E).coeff i j p c d‖*(E).weight i j p:=
    fun p=>Finset.sum_nonneg(fun i _=>mul_nonneg (norm_nonneg _) ((E).weight_nonneg i j p))
  have hb:∀p:ActualOccupiedTwoBandPaths×Fin 4,
      (∑i:SpinSite N,‖(E).coeff i j p c d‖*(E).weight i j p)≤
      actualOldHistoryErrorScalarPathPrice432 stride a η K F p:=by
    intro p
    rw [←actualOldHistoryErrorWeightedEnvelopeColumnEq432 hs U cut r stride a η K F j p]
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right
      (actualOldHistoryBandErrorEnvelope_bound432 hs cut r stride a η K hη hK F hFourier U i j p c d
        (hAP i.1 p)) ((E).weight_nonneg i j p)
  have hE:=Summable.of_nonneg_of_le h0 hb hS
  exact ⟨hE,(hE.tsum_le_tsum hb hS).trans hBudget⟩

end
end Step17Source.Occupied.Marked
