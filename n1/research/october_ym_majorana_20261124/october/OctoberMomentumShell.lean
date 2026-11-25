-- SPDX-License-Identifier: Apache-2.0
import YM.Next.STATIONARY.OneLoop.MomentumIntegral

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.Lattice YM.Stationary YM.Stationary.Audience MeasureTheory

/-- Angular reduction of the actual four-dimensional pole on the unit shell. -/
theorem momentum_pole {G : Gauge} {μ : ℝ} (hμ : 0 < μ) (h1 : μ ≤ 1) :
    cartWeight * (∫ x in orbShell μ, poleVec G (exileE x)) =
      -G.slopeConstant * Real.log μ⁻¹ := by
  have point (x : Gaia) : poleVec G (exileE x) =
      4 * G.casimir * (opJen (springAx 1) x 2 - 4 * jetMix x 1 0 - snowY x) := by
    change 4*G.casimir*((x 1)^2/‖x‖^6-4*(x 1)^2*(x 0)^2/‖x‖^8-(‖x‖^4)⁻¹) = _
    rw [opJen, springTouch, jetMix, snowY]
    ring
  have radial : IntegrableOn snowY (orbShell μ) volume := by
    change IntegrableOn (fun x : Gaia => (‖x‖^4)⁻¹) _ _
    simpa using geoS hμ (fun _ => 1) continuous_const 4
  have angular := joy_paid hμ (springAx 1) 2
  have mixed := (joy_meal hμ 1 0).const_mul 4
  simp_rw [point]
  rw [integral_const_mul, integral_sub (f:=fun x => opJen (springAx 1) x 2 - 4 * jetMix x 1 0) (angular.sub mixed) radial,
    integral_sub angular mixed, integral_const_mul]
  change cartWeight*(4*G.casimir*(joyAx μ (springAx 1) 2-4*joyMix μ 1 0-landX μ)) = _
  rw [joy_two hμ, joy_heights hμ 1 0 (by decide), show landX μ = _ from polar_m μ hμ h1]
  unfold cartWeight Gauge.slopeConstant
  field_simp
  ring

private theorem shell_subset {r R : ℝ} (hrR : r ≤ R) : orbShell R ⊆ orbShell r :=
  fun _ hx => ⟨hrR.trans_lt hx.1, hx.2⟩

/-- The original pole pays the exact logarithm between both radii. -/
theorem momentum_pole_interval {G : Gauge} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hR : R ≤ 1) :
    cartWeight * (∫ x in orbShell r \ orbShell R, poleVec G (exileE x)) =
      -G.slopeConstant * Real.log (R/r) := by
  rw [setIntegral_sdiff (f:=fun x => poleVec G (exileE x)) shell_meas (poleBudget (G:=G) hr) (shell_subset hrR),mul_sub,
    momentum_pole hr (hrR.trans hR), momentum_pole (hr.trans_le hrR) hR,
    Real.log_inv,Real.log_inv,Real.log_div (hr.trans_le hrR).ne' hr.ne']
  ring

/-- A comparison of the one-loop determinant integrand on an interior shell.
    The two radial integrals keep both endpoints and the original mass. -/
theorem lattice_shell_error {G : Gauge} {D μ r R : ℝ} {F : Track → ℂ}
    (hF : IntegrableOn (fun x : Gaia => (F (exileE x)).re) (orbShell r) volume)
    (wave : Waves2 D μ F G) (hr : 0 < r) (hμ : μ ≤ r) (hrR : r ≤ R) (hR : R ≤ 1) :
    |cartWeight * (∫ x in orbShell r \ orbShell R, (F (exileE x)).re) +
      G.slopeConstant * Real.log (R/r)| ≤
      cartWeight * D * (2*Real.pi^2*(R-r) + Real.pi^2*μ^2*(r⁻¹^2-R⁻¹^2)) := by
  let I := orbShell r \ orbShell R
  let g (x : Gaia) := (F (exileE x)).re
  let H (x : Gaia) := poleVec G (exileE x)
  have sub : I ⊆ orbShell r := Set.sdiff_subset
  have geo (n : ℕ) : IntegrableOn (fun x : Gaia => (‖x‖^n)⁻¹) (orbShell r) volume := by
    simpa using geoS hr (fun _ => 1) continuous_const n
  have envelope := ((geo 3).mono_set sub).const_mul D
  have mass := ((geo 6).mono_set sub).const_mul (D*μ^2)
  have estimate : ‖∫ x in I, g x - H x‖ ≤ ∫ x in I, D*(‖x‖^3)⁻¹+(D*μ^2)*(‖x‖^6)⁻¹ := by
    apply norm_integral_le_of_norm_le (envelope.add mass)
    filter_upwards [ae_restrict_mem (shell_meas.diff shell_meas : MeasurableSet I)] with x hx
    have bound := wave (exileE x) (cradleFront _ (shell_on hx.1)) (hμ.trans hx.1.1.le)
    have realPart := Complex.abs_re_le_norm (F (exileE x) - (H x : ℂ))
    rw [Complex.sub_re, Complex.ofReal_re] at realPart
    exact (Real.norm_eq_abs _).trans_le (realPart.trans (bound.trans_eq (by rw [div_eq_mul_inv,div_eq_mul_inv]; rfl)))
  have radial (n : ℕ) : (∫ x in I, (‖x‖^n)⁻¹) =
      (∫ x : Gaia in orbShell r, (‖x‖^n)⁻¹) - ∫ x : Gaia in orbShell R, (‖x‖^n)⁻¹ :=
    setIntegral_sdiff shell_meas (geo n) (shell_subset hrR)
  rw [integral_add envelope mass,integral_const_mul,integral_const_mul,
    radial 3,radial 6,(peel_p r hr (hrR.trans hR)).1,(peel_p R (hr.trans_le hrR) hR).1,
    (peel_p r hr (hrR.trans hR)).2,(peel_p R (hr.trans_le hrR) hR).2] at estimate
  have pole := momentum_pole_interval (G:=G) hr hrR hR
  change cartWeight * (∫ x in I, H x) = _ at pole
  change |cartWeight * (∫ x in I, g x) + _| ≤ _
  rw [show G.slopeConstant * Real.log (R/r) = -(cartWeight*(∫ x in I, H x)) by linarith only [pole],
    ← sub_eq_add_neg, ← mul_sub, ← integral_sub (f:=g) (g:=H) (hF.mono_set sub) ((poleBudget (G:=G) hr).mono_set sub),
    abs_mul,abs_of_pos cart_weight_pos,← Real.norm_eq_abs]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left estimate cart_weight_pos.le
    _ = _ := by ring

/-- A single error constant works for all determinant data covered by the
    October stationary comparison, before the mass and the two radii are chosen. -/
theorem wilson_shell_error {G : Gauge} (hG : G.Simple) {V : Jar G}
    {η C ε : ℝ} (fees : V.fees η C) (grey : V.grey) (he : 0 < ε) (hη : 0 < η) (D A : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (p : Orion V η D ε A) (r R : ℝ),
      p.μ ≤ r → r ≤ R → R ≤ 1 →
      let F := keelRay (amena p.μ G (p.l.combine V).cast) p.a
      |cartWeight * (∫ x in orbShell r \ orbShell R, (F (exileE x)).re) +
        G.slopeConstant * Real.log (R/r)| ≤
        cartWeight * B * (2*Real.pi^2*(R-r) + Real.pi^2*p.μ^2*(r⁻¹^2-R⁻¹^2)) := by
  obtain ⟨_,B,_,hB,paid⟩ := astronomy fees grey he hη hG D A
  refine ⟨B,hB,fun p r R hμ hr hR => ?_⟩
  obtain ⟨_,_,_,_,strip⟩ := p.rate.done
  have integrable : IntegrableOn (fun x : Gaia =>
      (keelRay (amena p.μ G (p.l.combine V).cast) p.a (exileE x)).re) boundsEarth volume :=
    (astute _ (keel_hold p.a strip)).re
  exact lattice_shell_error (integrable.mono_set (fun _ hx => shell_on hx))
    (paid p).2 (p.rate.amount.1.trans_le hμ) hμ hr hR

end OctoberRecovery.Stationary

#print axioms OctoberRecovery.Stationary.momentum_pole
#print axioms OctoberRecovery.Stationary.momentum_pole_interval
#print axioms OctoberRecovery.Stationary.lattice_shell_error
#print axioms OctoberRecovery.Stationary.wilson_shell_error
