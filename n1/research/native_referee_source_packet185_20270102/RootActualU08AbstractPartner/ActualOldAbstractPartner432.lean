import ActualOldAbstractChiralEnergyKernel432
import Mathlib.Algebra.Star.Module
noncomputable section
namespace B7ActualOldOriginalObsGauge
open scoped Matrix
variable {I:Type*}[Fintype I][DecidableEq I]
def oldAbstractPartner432 (C:Matrix I I ℂ)(f:I→ℂ)(σ:ℂ):I→ℂ :=
  σ • (C*ᵥstar f)

theorem oldAbstractConjChiral432 (J:Matrix I I ℂ)(hJ:star J=J)
    (f:I→ℂ)(σ:ℂ)(hf:f ᵥ* J=σ • f)(hr:star σ=σ):
    J*ᵥstar f=σ • star f:=by
  have h:=congrArg star hf
  rw [Matrix.star_vecMul] at h
  change star J*ᵥstar f=star (σ • f) at h
  rw [hJ,star_smul,hr] at h
  exact h

theorem oldAbstractPartnerChiral432 (J C:Matrix I I ℂ)(hJ:star J=J)(hcomm:J*C=C*J)
    (f:I→ℂ)(σ:ℂ)(hf:f ᵥ* J=σ • f)(hr:star σ=σ):
    J*ᵥoldAbstractPartner432 C f σ=σ • oldAbstractPartner432 C f σ:=by
  unfold oldAbstractPartner432
  rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,hcomm,←Matrix.mulVec_mulVec,
    oldAbstractConjChiral432 J hJ f σ hf hr,Matrix.mulVec_smul]

theorem oldAbstractPartnerCharge432 (C:Matrix I I ℂ)(hc:(-C)*C=1)(f:I→ℂ)(σ:ℂ):
    (-C)*ᵥoldAbstractPartner432 C f σ=σ • star f:=by
  unfold oldAbstractPartner432
  rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,hc,Matrix.one_mulVec]

theorem oldAbstractRetainedPositiveMassPair432 (K J C:Matrix I I ℂ)(m:ℝ)
    (hJ:star J=J)(hΓ:star K=J*K*J)(hc:K+star K=(2*(m:ℂ)) • (star K*K))(hC:(-C)*C=1)
    (f:I→ℂ)(σ:ℂ)(hσ:σ*σ=1)(hf:f ᵥ* J=σ • f)(hr:star σ=σ):
    σ*(f⬝ᵥ((K*(-C))*ᵥoldAbstractPartner432 C f σ))=
      (m:ℂ)*(star (K*ᵥstar f)⬝ᵥ(K*ᵥstar f)):=by
  rw [←Matrix.mulVec_mulVec,oldAbstractPartnerCharge432 C hC f σ,Matrix.mulVec_smul,dotProduct_smul,smul_eq_mul]
  rw [←mul_assoc,hσ,one_mul]
  rw [actualOldAbstractChiralEnergyKernel432 K J m hΓ hc f (star f) σ hσ hf (oldAbstractConjChiral432 J hJ f σ hf hr)]
  rw [actualOldAbstractGramEnergy432]
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.oldAbstractConjChiral432
#print axioms B7ActualOldOriginalObsGauge.oldAbstractPartnerChiral432
#print axioms B7ActualOldOriginalObsGauge.oldAbstractPartnerCharge432
#print axioms B7ActualOldOriginalObsGauge.oldAbstractRetainedPositiveMassPair432
