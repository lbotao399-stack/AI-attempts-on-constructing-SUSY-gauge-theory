import ActualOldHistoryBandGroupedErrorRowPrice432

/-! Exact literal same-field, same-cap actual T/E path coefficient
difference when changing ONLY the finite nonempty smooth history.
No use here of analytic rate; actual scalar Fourier difference is
a separate true physical source. Both paths retain their original
lift, complete reads, endpoints and AP. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix
noncomputable section
variable {N:ℕ+}
variable (hs hs':List ActualSmoothOccupiedStep)(U:Paper.GaugeField N)(cut:Paper.Lattice N)

theorem actualOldHistoryTransportDepthDifferenceCoeff432
    (x y:SpinSite N)(p:ActualOccupiedFourierPath)(c d:Fin 3):
    (actualOldHistoryBandBlockCoeff432 hs' U cut x y p-
      actualOldHistoryBandBlockCoeff432 hs U cut x y p) c d=
    if actualOccupiedPaperRouteEnd x.1 (actualOccupiedOrderedRoute p.1 p.2)=y.1 then
      ((actualOldHistoryBandFourier432 hs' p.1 x.2 y.2-
        actualOldHistoryBandFourier432 hs p.1 x.2 y.2)/24*
        actualOccupiedPaperAP cut x.1 (actualOccupiedOrderedRoute p.1 p.2))*
        Paper.adjoint (actualOccupiedPaperTransport U x.1
          (actualOccupiedOrderedRoute p.1 p.2)) c d
    else 0:=by
  unfold actualOldHistoryBandBlockCoeff432
  split <;> simp_all [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

variable (η K:ℝ)
theorem actualOldHistoryErrorDepthDifferenceCoeff432
    (x y:SpinSite N)(p:ActualOccupiedTwoBandPaths×Fin 4)(c d:Fin 3):
    (actualOldHistoryBandErrorCoeff432 hs' U cut η K x y p-
      actualOldHistoryBandErrorCoeff432 hs U cut η K x y p) c d=
    if actualOccupiedPaperRouteEnd x.1 (actualBandJoinedRoute p.1)=y.1 then
      (((actualOldHistoryBandFourier432 hs' p.1.1.1 x.2 p.2-
         actualOldHistoryBandFourier432 hs p.1.1.1 x.2 p.2)*
         actualOldHistoryBandFourier432 hs' p.1.2.1 p.2 y.2+
        actualOldHistoryBandFourier432 hs p.1.1.1 x.2 p.2*
        (actualOldHistoryBandFourier432 hs' p.1.2.1 p.2 y.2-
         actualOldHistoryBandFourier432 hs p.1.2.1 p.2 y.2))/(24:ℂ)^2*
        actualOccupiedPaperAP cut x.1 (actualBandJoinedRoute p.1))*
        actualBandCappedDifference U x.1 η K p.1 c d
    else 0:=by
  unfold actualOldHistoryBandErrorCoeff432
  split <;> simp_all [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem actualOldHistoryTransportDepthDifferenceEntryPrice432
    (x y:SpinSite N)(p:ActualOccupiedFourierPath)(c d:Fin 3)
    (C:ℝ)(hC:0≤C)
    (hF:‖actualOldHistoryBandFourier432 hs' p.1 x.2 y.2-
      actualOldHistoryBandFourier432 hs p.1 x.2 y.2‖≤C)
    (hAP:‖actualOccupiedPaperAP cut x.1 (actualOccupiedOrderedRoute p.1 p.2)‖=1)
    (hAd:‖Paper.adjoint (actualOccupiedPaperTransport U x.1
      (actualOccupiedOrderedRoute p.1 p.2)) c d‖≤1):
    ‖(actualOldHistoryBandBlockCoeff432 hs' U cut x y p-
      actualOldHistoryBandBlockCoeff432 hs U cut x y p) c d‖≤
      if actualOccupiedPaperRouteEnd x.1 (actualOccupiedOrderedRoute p.1 p.2)=y.1 then C/24 else 0:=by
  rw [actualOldHistoryTransportDepthDifferenceCoeff432]
  split
  · simp only [norm_mul,norm_div,Complex.norm_ofNat,hAP,mul_one]
    exact (mul_le_of_le_one_right (by positivity) hAd).trans
      (div_le_div_of_nonneg_right hF (by norm_num))
  · simp

theorem actualOldHistoryErrorDepthDifferenceEntryPrice432
    (x y:SpinSite N)(p:ActualOccupiedTwoBandPaths×Fin 4)(c d:Fin 3)
    (C D Cδ Dδ:ℝ)(hC:0≤C)(hD:0≤D)(hCδ:0≤Cδ)(hDδ:0≤Dδ)
    (hη:0<η)(hK:0<K)
    (hF:‖actualOldHistoryBandFourier432 hs p.1.1.1 x.2 p.2‖≤C)
    (hG:‖actualOldHistoryBandFourier432 hs' p.1.2.1 p.2 y.2‖≤D)
    (hFδ:‖actualOldHistoryBandFourier432 hs' p.1.1.1 x.2 p.2-
      actualOldHistoryBandFourier432 hs p.1.1.1 x.2 p.2‖≤Cδ)
    (hGδ:‖actualOldHistoryBandFourier432 hs' p.1.2.1 p.2 y.2-
      actualOldHistoryBandFourier432 hs p.1.2.1 p.2 y.2‖≤Dδ)
    (hAP:‖actualOccupiedPaperAP cut x.1 (actualBandJoinedRoute p.1)‖=1):
    ‖(actualOldHistoryBandErrorCoeff432 hs' U cut η K x y p-
      actualOldHistoryBandErrorCoeff432 hs U cut η K x y p) c d‖≤
      if actualOccupiedPaperRouteEnd x.1 (actualBandJoinedRoute p.1)=y.1 then
      ((Cδ*D+C*Dδ)/(24:ℝ)^2)*(2*K*η*(1+(actualBandJoinedRoute p.1).length:ℝ)^2)
      else 0:=by
  rw [actualOldHistoryErrorDepthDifferenceCoeff432]
  split
  · simp only [norm_mul,norm_div,norm_pow,Complex.norm_ofNat,hAP,mul_one]
    have he:=actualOldHistoryBandCappedEntryBound432 U x.1 η K hη hK p.1 c d
    refine mul_le_mul (div_le_div_of_nonneg_right ?_ (by norm_num)) he (norm_nonneg _) (by positivity)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul hFδ hG (norm_nonneg _) hCδ)
      (mul_le_mul hF hGδ (norm_nonneg _) hC)
  · simp

end Step17Source.Occupied.Marked
