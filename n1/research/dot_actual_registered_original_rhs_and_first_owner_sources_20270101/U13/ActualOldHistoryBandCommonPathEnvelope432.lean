import ActualOldHistoryBandColumnPathPrice432

/-! Genuine common positive physical path envelope, fixed
geometry and actual Fourier majorant before chart choice.
Unlike sup of signed rows, each literal selected label has
its own bound uniformly all real fields. The complete
positive row/column sum is then the same fixed covering
geometric series from the primary strip. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
noncomputable section
variable {N:ℕ+}{Read:Type}
variable (hs:List ActualSmoothOccupiedStep)(cut:Paper.Lattice N)
variable (r:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ)
variable (η K:ℝ)(hη:0<η)(hK:0<K)
variable (F:LiftVector→ℝ)(hF:∀z,0≤F z)
variable (hFourier:∀z α β,‖actualOldHistoryBandFourier432 hs z α β‖≤F z)

/-- Unweighted physical common block-entry majorant of one
literal input/output path. Numerical endpoint equivalence
is fixed before selecting the held chart. -/
def actualOldHistoryBandTransportEnvelope432(i j:SpinSite N)(p:ActualOccupiedFourierPath):ℝ:=
  if actualOccupiedPaperRouteEnd i.1 (actualOccupiedOrderedRoute p.1 p.2)=j.1 then F p.1/24 else 0

def actualOldHistoryBandErrorEnvelope432(i j:SpinSite N)(p:ActualOccupiedTwoBandPaths×Fin 4):ℝ:=
  if actualOccupiedPaperRouteEnd i.1 (actualBandJoinedRoute p.1)=j.1 then
    F p.1.1.1*F p.1.2.1/(24:ℝ)^2*
      (2*K*η*(1+(actualBandJoinedRoute p.1).length:ℝ)^2)
  else 0

theorem actualOldHistoryBandTransportEnvelope_nonneg432(i j:SpinSite N)(p:ActualOccupiedFourierPath):
    0≤actualOldHistoryBandTransportEnvelope432 F i j p:=by
  unfold actualOldHistoryBandTransportEnvelope432
  split <;> first | positivity | exact div_nonneg (hF _) (by norm_num)

theorem actualOldHistoryBandErrorEnvelope_nonneg432(i j:SpinSite N)(p:ActualOccupiedTwoBandPaths×Fin 4):
    0≤actualOldHistoryBandErrorEnvelope432 η K F i j p:=by
  unfold actualOldHistoryBandErrorEnvelope432
  split
  · exact mul_nonneg (div_nonneg (mul_nonneg (hF _) (hF _)) (by positivity)) (by positivity)
  · norm_num

theorem actualOldHistoryBandTransportEnvelope_bound432
    (U:Paper.GaugeField N)(i j:SpinSite N)(p:ActualOccupiedFourierPath)(c d:Fin 3)
    (hAP:‖actualOccupiedPaperAP cut i.1 (actualOccupiedOrderedRoute p.1 p.2)‖=1)
    (hAd:‖Paper.adjoint (actualOccupiedPaperTransport U i.1
      (actualOccupiedOrderedRoute p.1 p.2)) c d‖≤1):
    ‖(actualOldHistoryBandTransportBank432 hs U cut r stride a).coeff i j p c d‖≤
      actualOldHistoryBandTransportEnvelope432 F i j p:=by
  unfold actualOldHistoryBandTransportEnvelope432
  by_cases hp:actualOccupiedPaperRouteEnd i.1 (actualOccupiedOrderedRoute p.1 p.2)=j.1
  · simp only [actualOldHistoryBandTransportBank432,actualOldHistoryBandBlockCoeff432,hp,if_true,
      Matrix.smul_apply,smul_eq_mul,norm_mul,norm_div,Complex.norm_ofNat,hAP,mul_one]
    exact (mul_le_of_le_one_right (by positivity) hAd).trans
      (div_le_div_of_nonneg_right (hFourier p.1 i.2 j.2) (by norm_num))
  · simp [actualOldHistoryBandTransportBank432,actualOldHistoryBandBlockCoeff432,hp]

theorem actualOldHistoryBandErrorEnvelope_bound432
    (U:Paper.GaugeField N)(i j:SpinSite N)(p:ActualOccupiedTwoBandPaths×Fin 4)(c d:Fin 3)
    (hAP:‖actualOccupiedPaperAP cut i.1 (actualBandJoinedRoute p.1)‖=1):
    ‖(actualOldHistoryBandErrorBank432 hs U cut η K r stride a).coeff i j p c d‖≤
      actualOldHistoryBandErrorEnvelope432 η K F i j p:=by
  have hh:=actualOldHistoryBandCappedEntryBound432 U i.1 η K hη hK p.1 c d
  unfold actualOldHistoryBandErrorEnvelope432
  by_cases hp:actualOccupiedPaperRouteEnd i.1 (actualBandJoinedRoute p.1)=j.1
  · simp only [actualOldHistoryBandErrorBank432,actualOldHistoryBandErrorCoeff432,hp,if_true,
      Matrix.smul_apply,smul_eq_mul,norm_mul,norm_div,norm_pow,Complex.norm_ofNat,hAP,mul_one]
    exact mul_le_mul (div_le_div_of_nonneg_right
      (mul_le_mul (hFourier _ i.2 p.2) (hFourier _ p.2 j.2) (norm_nonneg _) (hF _))
      (by positivity)) hh (norm_nonneg _) (by positivity)
  · simp [actualOldHistoryBandErrorBank432,actualOldHistoryBandErrorCoeff432,hp]

/-- Summing the fixed envelope over physical target sites,
at one exact path label, has no site volume. -/
theorem actualOldHistoryBandTransportEnvelopeRowEq432(i:SpinSite N)(p:ActualOccupiedFourierPath):
    (∑j:SpinSite N,actualOldHistoryBandTransportEnvelope432 F i j p)=4*(F p.1/24):=by
  classical
  rw [Fintype.sum_prod_type]
  simp [actualOldHistoryBandTransportEnvelope432,eq_comm]

theorem actualOldHistoryBandErrorEnvelopeRowEq432(i:SpinSite N)(p:ActualOccupiedTwoBandPaths×Fin 4):
    (∑j:SpinSite N,actualOldHistoryBandErrorEnvelope432 η K F i j p)=
      4*(F p.1.1.1*F p.1.2.1/(24:ℝ)^2*
        (2*K*η*(1+(actualBandJoinedRoute p.1).length:ℝ)^2)):=by
  classical
  rw [Fintype.sum_prod_type]
  simp [actualOldHistoryBandErrorEnvelope432,eq_comm]

end
end Step17Source.Occupied.Marked
