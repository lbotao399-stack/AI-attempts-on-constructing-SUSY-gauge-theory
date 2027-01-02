import ActualOldRetainedPositiveMassPair432
import ActualOldCenteredPhysicalRetainedMassJet432
import ActualOldPositiveSlopeKernel432
import XuGap.ActualU2ChargeOrientation
noncomputable section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2SpinReality XuGap.ActualU2ChargeOrientation
open scoped Matrix BigOperators

theorem actualOldRetainedPartnerRow432 {n:ℕ}[NeZero n](f:Slot n→ℂ)(σ:ℂ)
    (hf:f ᵥ* chir=σ • f)(hr:star σ=σ):
    actualOldRetainedPartner432 f σ ᵥ* chir=σ • actualOldRetainedPartner432 f σ:=by
  rw [←chir_transpose,Matrix.vecMul_transpose]
  exact actualOldRetainedPartnerChiral432 f σ hf hr

theorem actualOldRetainedPhysicalPairNonneg432 (g0:Geometry)(U:Config g0.n)(β m:ℝ)
    (hA:gaugeDensity β U≠0)(hm:0<m)(hm1:m<1)
    (f:Slot g0.n→ℂ)(σ:ℂ)(hσ:σ*σ=1)(hf:f ᵥ* chir=σ • f)(hr:star σ=σ):
    0≤(oldRetainedPairCentered432 U f (actualOldRetainedPartner432 f σ) σ (m:ℂ)).re:=by
  rw [actualOldRetainedPositiveMassPair432 U β m hA hm hm1 f σ hσ hf hr,oldGramExact432]
  rw [←Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_nonneg (mul_nonneg hm.le (Finset.sum_nonneg (fun _ _=>Complex.normSq_nonneg _)))
    (actual_pointwise_massive_positive g0 β U hA m hm hm1.le).le

theorem actualOldRetainedOriginSlopeNonneg432 (g0:Geometry)(U:Config g0.n)(β:ℝ)
    (f:Slot g0.n→ℂ)(σ:ℂ)(hA:gaugeDensity β U≠0)
    (hσ:σ*σ=1)(hf:f ᵥ* chir=σ • f)(hr:star σ=σ)
    (hidx:∃j:ℤ,((chir:Op g0.n)*(1-overlap U)).trace=((4*j:ℤ):ℂ)):
    let g:=actualOldRetainedPartner432 f σ
    0≤(σ*(actualOldRawMicroscopicInsertions432 U f g-
      oldRetainedPairContact432 f g*oldMassVacSlope (overlap U))).re:=by
  intro g
  have hg:=actualOldRetainedPartnerRow432 f σ hf hr
  have hD:=actualOldCenteredPhysicalMassJet432 g0 U β f g σ σ hA hσ hf hg hidx
  have h0:=actualOldCenteredPhysicalMassAtZero432 g0 U β f g σ σ hA hσ hf hg hidx
  exact oldPositiveRightSlope432 _ _ hD h0 (fun t ht ht1=>
    actualOldRetainedPhysicalPairNonneg432 g0 U β t hA ht ht1 f σ hσ hf hr)

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actualOldRetainedPartnerRow432
#print axioms B7ActualOldOriginalObsGauge.actualOldRetainedPhysicalPairNonneg432
#print axioms B7ActualOldOriginalObsGauge.actualOldRetainedOriginSlopeNonneg432
