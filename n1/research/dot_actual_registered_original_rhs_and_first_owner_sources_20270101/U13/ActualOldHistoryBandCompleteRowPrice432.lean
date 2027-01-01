import ActualOldHistoryBandCommonPathEnvelope432

/-! Full complete positive row envelope and exact scalar
geometric supplier. The original actual Fourier strip gives
summable scalar path weights at converted rate; all finite
site/spin sums are paid once before taking complete countable
positive sum. No signed inverse or sup of summed row. -/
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

def actualOldHistoryTransportScalarPathPrice432(p:ActualOccupiedFourierPath):ℝ:=
  4*(F p.1/24)*Real.exp(a*stride*(actualOccupiedOrderedRoute p.1 p.2).length)

def actualOldHistoryErrorScalarPathPrice432(p:ActualOccupiedTwoBandPaths×Fin 4):ℝ:=
  4*(F p.1.1.1*F p.1.2.1/(24:ℝ)^2*
    (2*K*η*(1+(actualBandJoinedRoute p.1).length:ℝ)^2))*
    Real.exp(a*stride*((actualBandJoinedRoute p.1).length+(actualBandComparisonRoute p.1).length))

theorem actualOldHistoryTransportWeightedEnvelopeRowEq432(i:SpinSite N)(p:ActualOccupiedFourierPath):
    (∑j:SpinSite N,actualOldHistoryBandTransportEnvelope432 F i j p*(T).weight i j p)=
      actualOldHistoryTransportScalarPathPrice432 stride a F p:=by
  simp only [actualOldHistoryBandTransportBank432,←Finset.sum_mul]
  rw [actualOldHistoryBandTransportEnvelopeRowEq432]
  rfl

theorem actualOldHistoryErrorWeightedEnvelopeRowEq432(i:SpinSite N)(p:ActualOccupiedTwoBandPaths×Fin 4):
    (∑j:SpinSite N,actualOldHistoryBandErrorEnvelope432 η K F i j p*(E).weight i j p)=
      actualOldHistoryErrorScalarPathPrice432 stride a η K F p:=by
  simp only [actualOldHistoryBandErrorBank432,←Finset.sum_mul]
  rw [actualOldHistoryBandErrorEnvelopeRowEq432]
  rfl

/-- Positive complete path mass at a genuine input root.
hS/hBudget is the analytic actual Fourier majorant geometric
sum, independently proved at converted fine-unit rate. -/
theorem actualOldHistoryTransportCompleteRowPrice432(i:SpinSite N)(c d:Fin 3)(B:ℝ)
    (hAP:∀x p,‖actualOccupiedPaperAP cut x (actualOccupiedOrderedRoute p.1 p.2)‖=1)
    (hAd:∀x p,‖Paper.adjoint (actualOccupiedPaperTransport U x
      (actualOccupiedOrderedRoute p.1 p.2)) c d‖≤1)
    (hS:Summable(actualOldHistoryTransportScalarPathPrice432 stride a F))
    (hBudget:(∑'p,actualOldHistoryTransportScalarPathPrice432 stride a F p)≤B):
    Summable(fun p:ActualOccupiedFourierPath=>∑j:SpinSite N,‖(T).coeff i j p c d‖*(T).weight i j p)∧
      (∑'p:ActualOccupiedFourierPath,∑j:SpinSite N,‖(T).coeff i j p c d‖*(T).weight i j p)≤B:=by
  have h0:∀p:ActualOccupiedFourierPath,0≤∑j:SpinSite N,‖(T).coeff i j p c d‖*(T).weight i j p:=
    fun p=>Finset.sum_nonneg(fun j _=>mul_nonneg (norm_nonneg _) ((T).weight_nonneg i j p))
  have hb:∀p:ActualOccupiedFourierPath,
      (∑j:SpinSite N,‖(T).coeff i j p c d‖*(T).weight i j p)≤
      actualOldHistoryTransportScalarPathPrice432 stride a F p:=by
    intro p
    rw [←actualOldHistoryTransportWeightedEnvelopeRowEq432 hs U cut r stride a F i p]
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_right
      (actualOldHistoryBandTransportEnvelope_bound432 hs cut r stride a F hFourier U i j p c d
        (hAP i.1 p) (hAd i.1 p)) ((T).weight_nonneg i j p)
  have hT:=Summable.of_nonneg_of_le h0 hb hS
  exact ⟨hT,(hT.tsum_le_tsum hb hS).trans hBudget⟩

theorem actualOldHistoryErrorCompleteRowPrice432(i:SpinSite N)(c d:Fin 3)(B:ℝ)
    (hAP:∀x p,‖actualOccupiedPaperAP cut x (actualBandJoinedRoute p.1)‖=1)
    (hS:Summable(actualOldHistoryErrorScalarPathPrice432 stride a η K F))
    (hBudget:(∑'p,actualOldHistoryErrorScalarPathPrice432 stride a η K F p)≤B):
    Summable(fun p:ActualOccupiedTwoBandPaths×Fin 4=>∑j:SpinSite N,‖(E).coeff i j p c d‖*(E).weight i j p)∧
      (∑'p:ActualOccupiedTwoBandPaths×Fin 4,∑j:SpinSite N,‖(E).coeff i j p c d‖*(E).weight i j p)≤B:=by
  have h0:∀p:ActualOccupiedTwoBandPaths×Fin 4,0≤∑j:SpinSite N,‖(E).coeff i j p c d‖*(E).weight i j p:=
    fun p=>Finset.sum_nonneg(fun j _=>mul_nonneg (norm_nonneg _) ((E).weight_nonneg i j p))
  have hb:∀p:ActualOccupiedTwoBandPaths×Fin 4,
      (∑j:SpinSite N,‖(E).coeff i j p c d‖*(E).weight i j p)≤
      actualOldHistoryErrorScalarPathPrice432 stride a η K F p:=by
    intro p
    rw [←actualOldHistoryErrorWeightedEnvelopeRowEq432 hs U cut r stride a η K F i p]
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_right
      (actualOldHistoryBandErrorEnvelope_bound432 hs cut r stride a η K hη hK F hFourier U i j p c d
        (hAP i.1 p)) ((E).weight_nonneg i j p)
  have hE:=Summable.of_nonneg_of_le h0 hb hS
  exact ⟨hE,(hE.tsum_le_tsum hb hS).trans hBudget⟩

end
end Step17Source.Occupied.Marked
