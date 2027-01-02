import ActualOldPhysicalRetainedMassInsertion432
import ActualOldRetainedIndexFourOrigin432
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix BigOperators

theorem actualOldCenteredPhysicalMassJet432 (g0:Geometry)(U:Config g0.n)(β:ℝ)
    (f g:Slot g0.n→ℂ)(σ spin:ℂ)(hA:gaugeDensity β U≠0)
    (hσ:σ*σ=1)(hf:f ᵥ* chir=σ • f)(hg:g ᵥ* chir=σ • g)
    (hidx:∃j:ℤ,((chir:Op g0.n)*(1-overlap U)).trace=((4*j:ℤ):ℂ)):
    HasDerivAt (oldRetainedPairCentered432 U f g spin)
      (spin*(actualOldRawMicroscopicInsertions432 U f g-
        oldRetainedPairContact432 f g*oldMassVacSlope (overlap U))) 0:=by
  have hsector:=actualOldRetainedSectorOfIndexFour432 U β hA hidx
  have hz:=actualOldRetainedOriginZero432 g0 U β f g σ hA hσ hf hg hsector
  have h:=actualOldRetainedPairCenteredDerivative432 U f g spin hz
  rw [(actualOldRawPhysicalMassInsertion432 U f g).deriv] at h
  exact h

theorem actualOldCenteredPhysicalMassAtZero432 (g0:Geometry)(U:Config g0.n)(β:ℝ)
    (f g:Slot g0.n→ℂ)(σ spin:ℂ)(hA:gaugeDensity β U≠0)
    (hσ:σ*σ=1)(hf:f ᵥ* chir=σ • f)(hg:g ᵥ* chir=σ • g)
    (hidx:∃j:ℤ,((chir:Op g0.n)*(1-overlap U)).trace=((4*j:ℤ):ℂ)):
    oldRetainedPairCentered432 U f g spin 0=0:=by
  have hsector:=actualOldRetainedSectorOfIndexFour432 U β hA hidx
  have hz:=actualOldRetainedOriginZero432 g0 U β f g σ hA hσ hf hg hsector
  simp [oldRetainedPairCentered432,hz]

theorem actualOldCenteredPhysicalMassScaledJet432 (g0:Geometry)(U:Config g0.n)(β:ℝ)
    (f g:Slot g0.n→ℂ)(σ spin a:ℂ)(hA:gaugeDensity β U≠0)
    (hσ:σ*σ=1)(hf:f ᵥ* chir=σ • f)(hg:g ᵥ* chir=σ • g)
    (hidx:∃j:ℤ,((chir:Op g0.n)*(1-overlap U)).trace=((4*j:ℤ):ℂ))
    (b:ℂ→ℂ)(bprime:ℂ)(hb:HasDerivAt b bprime 0)(hb0:b 0=0):
    HasDerivAt (fun z:ℂ=>Complex.exp (-b z)*oldRetainedPairCentered432 U f g spin (a*z))
      (a*spin*(actualOldRawMicroscopicInsertions432 U f g-
        oldRetainedPairContact432 f g*oldMassVacSlope (overlap U))) 0:=by
  have hMass := actualOldCenteredPhysicalMassJet432 g0 U β f g σ spin hA hσ hf hg hidx
  have hmul : HasDerivAt (fun z:ℂ=>a*z) a 0:=by simpa using (hasDerivAt_id (0:ℂ)).const_mul a
  have hM := hMass.comp_of_eq 0 hmul (by simp)
  have hB := (hb.neg.cexp)
  have hx := hB.fun_mul hM
  have h0:=actualOldCenteredPhysicalMassAtZero432 g0 U β f g σ spin hA hσ hf hg hidx
  simp only [Function.comp_def,Pi.neg_apply,hb0,neg_zero,Complex.exp_zero,mul_zero,h0,one_mul,zero_add,
    ] at hx
  have hEq : (spin*(actualOldRawMicroscopicInsertions432 U f g-
        oldRetainedPairContact432 f g*oldMassVacSlope (overlap U)))*a =
        a*spin*(actualOldRawMicroscopicInsertions432 U f g-
        oldRetainedPairContact432 f g*oldMassVacSlope (overlap U)) := by ring
  rw [hEq] at hx
  exact hx

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actualOldCenteredPhysicalMassJet432
#print axioms B7ActualOldOriginalObsGauge.actualOldCenteredPhysicalMassAtZero432
#print axioms B7ActualOldOriginalObsGauge.actualOldCenteredPhysicalMassScaledJet432
