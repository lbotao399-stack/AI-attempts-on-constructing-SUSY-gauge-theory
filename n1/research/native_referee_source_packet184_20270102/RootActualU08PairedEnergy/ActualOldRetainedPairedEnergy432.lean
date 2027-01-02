import ActualOldRetainedCenteredEnergy432
import ActualOldRetainedPairMassOriginZero432
import ActualOldAbstractChiralEnergyKernel432

noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2VacuumSign XuGap.ActualU2GWAlgebra
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

theorem actualOldKMassGamma432 (U:Config n)(β m:ℝ)(hA:gaugeDensity β U≠0)(hm:0<m)(hm1:m<1):
    star (actualOldKMass432 U m)=chir*actualOldKMass432 U m*chir:=by
  let K:=actualOldKMass432 U m
  have hu: IsUnit (massive U m) := (actual_A_massive_inverse β m U hA hm hm1.le).1
  have hr:=actualOldKMassDecomp432 U m hu
  have hg:=actual_inverse_gamma (massive U m) hu (massive_star β U hA m)
  rw [hr] at hg
  simp only [star_add,star_one,star_smul,mul_add,add_mul,one_mul,mul_one,mul_smul_comm,smul_mul_assoc,actual_chir_sq] at hg
  rw [show star (((1-m:ℝ):ℂ))=((1-m:ℝ):ℂ) from Complex.conj_ofReal _] at hg
  have he:((1-m:ℝ):ℂ) • star K=((1-m:ℝ):ℂ) • (chir*K*chir):=by
    change 1+((1-m:ℝ):ℂ) • star K=1+((1-m:ℝ):ℂ) • (chir*K*chir) at hg
    exact add_left_cancel hg
  have hn:((1-m:ℝ):ℂ)≠0:=by exact_mod_cast (by linarith:1-m≠0)
  exact (smul_right_inj hn).mp he

theorem actualOldKMassChiralEnergy432 (U:Config n)(β m:ℝ)(hA:gaugeDensity β U≠0)(hm:0<m)(hm1:m<1)
    (f g:Slot n→ℂ)(σ:ℂ)(hσ:σ*σ=1)(hf:f ᵥ* chir=σ • f)(hg:chir*ᵥg=σ • g):
    f⬝ᵥ(actualOldKMass432 U m*ᵥg)=
      (m:ℂ)*(f⬝ᵥ((star (actualOldKMass432 U m)*actualOldKMass432 U m)*ᵥg)):=by
  exact actualOldAbstractChiralEnergyKernel432 (actualOldKMass432 U m) (chir:Op n) m
    (actualOldKMassGamma432 U β m hA hm hm1) (actualOldKMassCircle432 U β m hA hm hm1)
    f g σ hσ hf hg

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actualOldKMassGamma432
#print axioms B7ActualOldOriginalObsGauge.actualOldKMassChiralEnergy432
