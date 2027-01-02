import ActualOldRetainedPairedEnergy432
import ActualOldAbstractPartner432

noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2SpinReality XuGap.ActualU2GWAlgebra
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

def actualOldRetainedPartner432 (f:Slot n→ℂ)(σ:ℂ):Slot n→ℂ :=
  oldAbstractPartner432 (charge:Op n) f σ

theorem actualOldChargeNegLeft432 : (-(charge:Op n))*charge=1:=by
  rw [←charge_transpose,←actual_charge_inv_transpose]
  exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp actual_charge_isUnit)

theorem actualOldRetainedPartnerChiral432 (f:Slot n→ℂ)(σ:ℂ)(hf:f ᵥ* chir=σ • f)(hr:star σ=σ):
    (chir:Op n)*ᵥactualOldRetainedPartner432 f σ=σ • actualOldRetainedPartner432 f σ:=by
  have hcomm:chir*(charge:Op n)=charge*chir:=by
    have h:=oldRetainedChargeCommutes432 (n:=n)
    simpa only [mul_neg,neg_mul,neg_inj] using h
  exact oldAbstractPartnerChiral432 (chir:Op n) (charge:Op n) actual_chir_star hcomm f σ hf hr

theorem actualOldRetainedPositiveMassPair432 (U:Config n)(β m:ℝ)(hA:gaugeDensity β U≠0)(hm:0<m)(hm1:m<1)
    (f:Slot n→ℂ)(σ:ℂ)(hσ:σ*σ=1)(hf:f ᵥ* chir=σ • f)(hr:star σ=σ):
    oldRetainedPairCentered432 U f (actualOldRetainedPartner432 f σ) σ (m:ℂ)=
      (m:ℂ)*(star (actualOldKMass432 U m*ᵥstar f)⬝ᵥ(actualOldKMass432 U m*ᵥstar f))*vacuum U m:=by
  rw [actualOldRetainedPairCenteredMass432 U f _ σ β m hA hm hm1]
  change (σ*(f⬝ᵥ((actualOldKMass432 U m*(-(charge:Op n)))*ᵥoldAbstractPartner432 (charge:Op n) f σ)))*vacuum U m=_
  rw [oldAbstractRetainedPositiveMassPair432 (actualOldKMass432 U m) (chir:Op n) (charge:Op n) m actual_chir_star
    (actualOldKMassGamma432 U β m hA hm hm1) (actualOldKMassCircle432 U β m hA hm hm1)
    actualOldChargeNegLeft432 f σ hσ hf hr]

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actualOldChargeNegLeft432
#print axioms B7ActualOldOriginalObsGauge.actualOldRetainedPartnerChiral432
#print axioms B7ActualOldOriginalObsGauge.actualOldRetainedPositiveMassPair432
