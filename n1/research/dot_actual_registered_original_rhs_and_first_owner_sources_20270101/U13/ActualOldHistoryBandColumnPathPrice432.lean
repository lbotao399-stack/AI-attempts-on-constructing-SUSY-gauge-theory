import ActualOldHistoryBandGroupedErrorRowPrice432

/-! Actual complete one-path column receiver: fixed physical
target, unique predecessor from the actual lifted route;
spin sum four, all true order labels retained. Same cap and
Fourier coefficients as row. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
noncomputable section
variable {N:ℕ+}{Read:Type}
variable (hs:List ActualSmoothOccupiedStep)(U:Paper.GaugeField N)(cut:Paper.Lattice N)
variable (r:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ)

theorem actualOldHistoryBandTransportColumnOnePath432
    (j:SpinSite N)(p:ActualOccupiedFourierPath)(c d:Fin 3)(C:ℝ)(hC:0≤C)
    (hFourier:∀α,‖actualOldHistoryBandFourier432 hs p.1 α j.2‖≤C)
    (hAP:∀x,‖actualOccupiedPaperAP cut x (actualOccupiedOrderedRoute p.1 p.2)‖=1)
    (hAd:∀x,‖Paper.adjoint (actualOccupiedPaperTransport U x
      (actualOccupiedOrderedRoute p.1 p.2)) c d‖≤1):
    (∑i:SpinSite N,‖(actualOldHistoryBandTransportBank432 hs U cut r stride a).coeff i j p c d‖*
      (actualOldHistoryBandTransportBank432 hs U cut r stride a).weight i j p)≤
      4*(C/24)*Real.exp (a*stride*(actualOccupiedOrderedRoute p.1 p.2).length):=by
  classical
  obtain ⟨src,hsrc,hunique⟩:=actualOldHistoryRouteEndSourceUnique432 j.1 (actualOccupiedOrderedRoute p.1 p.2)
  let w:=Real.exp (a*stride*(actualOccupiedOrderedRoute p.1 p.2).length)
  calc
    _≤∑i:SpinSite N,if i.1=src then (C/24)*w else 0:=by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi:i.1=src
      · have he:actualOccupiedPaperRouteEnd i.1 (actualOccupiedOrderedRoute p.1 p.2)=j.1:=hi ▸ hsrc
        simp only [actualOldHistoryBandTransportBank432,actualOldHistoryBandBlockCoeff432,he,if_true,
          Matrix.smul_apply,smul_eq_mul,norm_mul,norm_div,Complex.norm_ofNat,hAP,mul_one,hi]
        rw [if_pos hi]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_of_le_one_right (by positivity) (hAd i.1)).trans
            (div_le_div_of_nonneg_right (hFourier i.2) (by norm_num))) (Real.exp_nonneg _)
      · have he:actualOccupiedPaperRouteEnd i.1 (actualOccupiedOrderedRoute p.1 p.2)≠j.1:=fun h=>hi (hunique i.1 h)
        simp [actualOldHistoryBandTransportBank432,actualOldHistoryBandBlockCoeff432,he,hi]
    _=_:=by rw [Fintype.sum_prod_type];simp [w,mul_assoc]

variable (η K:ℝ)(hη:0<η)(hK:0<K)
theorem actualOldHistoryBandErrorColumnOnePath432
    (j:SpinSite N)(p:ActualOccupiedTwoBandPaths×Fin 4)(c d:Fin 3)(C D:ℝ)(hC:0≤C)(hD:0≤D)
    (hF:∀α,‖actualOldHistoryBandFourier432 hs p.1.1.1 α p.2‖≤C)
    (hG:‖actualOldHistoryBandFourier432 hs p.1.2.1 p.2 j.2‖≤D)
    (hAP:∀x,‖actualOccupiedPaperAP cut x (actualBandJoinedRoute p.1)‖=1):
    (∑i:SpinSite N,‖(actualOldHistoryBandErrorBank432 hs U cut η K r stride a).coeff i j p c d‖*
      (actualOldHistoryBandErrorBank432 hs U cut η K r stride a).weight i j p)≤
      4*((C*D/(24:ℝ)^2)*(2*K*η*(1+(actualBandJoinedRoute p.1).length:ℝ)^2))*
        Real.exp (a*stride*((actualBandJoinedRoute p.1).length+(actualBandComparisonRoute p.1).length)):=by
  classical
  obtain ⟨src,hsrc,hunique⟩:=actualOldHistoryRouteEndSourceUnique432 j.1 (actualBandJoinedRoute p.1)
  let δ:=2*K*η*(1+(actualBandJoinedRoute p.1).length:ℝ)^2
  let w:=Real.exp (a*stride*((actualBandJoinedRoute p.1).length+(actualBandComparisonRoute p.1).length))
  calc
    _≤∑i:SpinSite N,if i.1=src then (C*D/(24:ℝ)^2)*δ*w else 0:=by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi:i.1=src
      · have he:actualOccupiedPaperRouteEnd i.1 (actualBandJoinedRoute p.1)=j.1:=hi ▸ hsrc
        have hCap:=actualOldHistoryBandCappedEntryBound432 U i.1 η K hη hK p.1 c d
        simp only [actualOldHistoryBandErrorBank432,actualOldHistoryBandErrorCoeff432,he,if_true,
          Matrix.smul_apply,smul_eq_mul,norm_mul,norm_div,norm_pow,Complex.norm_ofNat,hAP,mul_one]
        rw [if_pos hi]
        have hFD:‖actualOldHistoryBandFourier432 hs p.1.1.1 i.2 p.2‖*
            ‖actualOldHistoryBandFourier432 hs p.1.2.1 p.2 j.2‖≤C*D:=
          mul_le_mul (hF i.2) hG (norm_nonneg _) hC
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (div_le_div_of_nonneg_right hFD (by positivity))
            (by simpa [δ] using hCap) (norm_nonneg _) (by positivity))
          (Real.exp_nonneg _)
      · have he:actualOccupiedPaperRouteEnd i.1 (actualBandJoinedRoute p.1)≠j.1:=fun h=>hi (hunique i.1 h)
        simp [actualOldHistoryBandErrorBank432,actualOldHistoryBandErrorCoeff432,he,hi]
    _=_:=by rw [Fintype.sum_prod_type];simp [δ,w,mul_assoc]

end
end Step17Source.Occupied.Marked
