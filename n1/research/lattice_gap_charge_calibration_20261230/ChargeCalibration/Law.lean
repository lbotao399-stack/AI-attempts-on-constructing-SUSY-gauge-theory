import ChargeCalibration.ActionRows

namespace ChargeCalibration
open MeasureTheory LatticeGap LatticeDag XuGap.ActualFiniteSU2OverlapU01

/-- Two instances below. The same Raw polynomial is evaluated on A
or pulled back from the twisted cover to a single period. -/
structure Law (n : ℕ) [NeZero n] where
  face : Config n → Squares n
  shape : ∀ x μ ν, Continuous fun U => face U x μ ν
  fermion : Config n → Obs n →ₗ[ℂ] ℂ
  site : ℝ → Config n → Site n → Raw →ₐ[ℂ] Obs n
  regular : ∀ a x Q, (fun U => site a U x Q) ∈ Compact.Good n
  integrable : ∀ β, ∀ O ∈ Compact.Good n,
    Integrable (fun U => (density (face U) β : ℂ) * fermion U (O U)) (linkMeasure n)

noncomputable def lawA (n : ℕ) [NeZero n] : Law n where
  face := plain n
  shape x μ ν := XuGap.ActualU1GaugeContinuityU01.plaquette_continuous x μ ν
  fermion U := berezin U 0
  site := polyAt
  regular a x Q := Compact.good_poly a x Q
  integrable β _ h := Compact.good_integrable β 0 h

noncomputable def lawP (n : ℕ) [NeZero n] : Law n where
  face := twisted n
  shape x μ ν := (XuGap.ActualU1GaugeContinuityU01.plaquette_continuous
    (Magnetic.embed x) μ ν).comp Periodic.lift_continuous
  fermion U := Magnetic.berezin U 0
  site a U x := Magnetic.polyAt a U (Magnetic.embed x)
  regular a x Q := Periodic.good_poly a (Magnetic.embed x) Q
  integrable β _ h := Periodic.good_integrable β 0 h

variable {n : ℕ} [NeZero n] (F : Law n)

/-- The profile one removes the derivative terms in a smear. -/
noncomputable def oneProfile (a : ℝ) (Q : Raw) : Config n → Obs n :=
  ∑ x, ((a : ℂ)^4) • (fun U => F.site a U x Q)

theorem one_good (a : ℝ) (Q : Raw) : oneProfile F a Q ∈ Compact.Good n :=
  Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (F.regular a x Q)

/-- The real part of the unnormalized integral, with no division by P. -/
noncomputable def value (β : ℝ) (O : Config n → Obs n) : ℝ :=
  (∫ U, (density (F.face U) β : ℂ) * F.fermion U (O U) ∂linkMeasure n).re

theorem value_add (β : ℝ) {O P : Config n → Obs n}
    (hO : O ∈ Compact.Good n) (hP : P ∈ Compact.Good n) :
    value F β (O+P) = value F β O + value F β P := by
  simp only [value, Pi.add_apply, map_add, mul_add]
  rw [integral_add (F.integrable β O hO) (F.integrable β P hP), Complex.add_re]

theorem value_smul (β c : ℝ) (O : Config n → Obs n) :
    value F β ((c : ℂ) • O) = c * value F β O := by
  simp only [value, Pi.smul_apply, map_smul, smul_eq_mul, mul_left_comm]
  rw [integral_const_mul]
  simp [Complex.mul_re]

end ChargeCalibration

#print axioms ChargeCalibration.one_good
#print axioms ChargeCalibration.value_add
#print axioms ChargeCalibration.value_smul
