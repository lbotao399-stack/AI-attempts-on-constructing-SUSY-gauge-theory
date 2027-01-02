import ActualOldRetainedPairCenteredMass432
import B7ActualOldOriginalAPPlusContact432

noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2VacuumSign XuGap.ActualU2GWAlgebra
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

def actualOldKMass432 (U:Config n)(m:ℝ):Op n := (1-overlap U)*(massive U m)⁻¹

theorem actualOldKMassDecomp432 (U:Config n)(m:ℝ)(h:IsUnit (massive U m)):
    (massive U m)⁻¹=1+((1-m:ℝ):ℂ) • actualOldKMass432 U m:=by
  have he:=massive_centered_factor432 U m h
  unfold actualOldKMass432
  rw [←he]; abel

theorem actualOldKMassCircle432 (U:Config n)(β m:ℝ)(hA:gaugeDensity β U≠0)(hm:0<m)(hm1:m<1):
    actualOldKMass432 U m+star (actualOldKMass432 U m)=
      (2*(m:ℂ)) • (star (actualOldKMass432 U m)*actualOldKMass432 U m):=by
  let K:=actualOldKMass432 U m
  have hR:=actualOldKMassDecomp432 U m (actual_A_massive_inverse β m U hA hm hm1.le).1
  have hC:=actual_A_inverse_energy_circle U β m hA hm hm1.le
  rw [hR] at hC
  change (((1+m:ℝ):ℂ) • ((1+((1-m:ℝ):ℂ) • K)+star (1+((1-m:ℝ):ℂ) • K)))=
    (2:ℂ) • ((1:Op n)+(m:ℂ) • (star (1+((1-m:ℝ):ℂ) • K)*(1+((1-m:ℝ):ℂ) • K))) at hC
  simp only [star_add,star_one,star_smul,Complex.conj_ofReal,
    add_mul,mul_add,one_mul,mul_one,mul_smul_comm,smul_mul_assoc,smul_smul] at hC
  push_cast at hC
  rw [star_sub,star_one,show star (m:ℂ)=(m:ℂ) from Complex.conj_ofReal m] at hC
  have hden:(1-(m:ℂ))^2≠0:=by
    apply pow_ne_zero;intro h
    have hh:(1:ℝ)=m:=by exact_mod_cast sub_eq_zero.mp h
    linarith
  have hscaled:(1-(m:ℂ))^2 • (K+star K-(2*(m:ℂ)) • (star K*K))=0:=by
    ext i j
    have hc:=congrArg (fun X:Op n=>X i j) hC
    simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.zero_apply,smul_eq_mul] at hc ⊢
    linear_combination hc
  exact sub_eq_zero.mp ((smul_eq_zero.mp hscaled).resolve_left hden)

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actualOldKMassDecomp432
#print axioms B7ActualOldOriginalObsGauge.actualOldKMassCircle432
