import YM.Next.STATIONARY.OneLoop.MomentumIntegral

set_option autoImplicit false
noncomputable section

namespace YM.OctoberShell
open YM.Stationary YM.Lattice MeasureTheory Metric
open scoped Topology

/-- The October continuum pole on a shell with two movable radii. -/
theorem pure_shell (G : Gauge) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    cartWeight * (∫ x in orbShell a \ orbShell b, poleVec G (exileE x)) =
      -G.slopeConstant * Real.log (b / a) := by
  have hsub : orbShell b ⊆ orbShell a := fun _ hx => ⟨lt_of_le_of_lt hab hx.1, hx.2⟩
  have hi : IntegrableOn (fun x : Gaia => poleVec G (exileE x)) (orbShell a) volume := poleBudget ha
  rw [setIntegral_sdiff shell_meas hi hsub, mul_sub,
    poleSpin ha (hab.trans hb), poleSpin (ha.trans_le hab) hb,
    Real.log_inv, Real.log_inv, Real.log_div (ha.trans_le hab).ne' ha.ne']
  ring

/-- The integrable defects in Waves2 retain their difference at the two radii. -/
theorem shell_error (G : Gauge) (F : Track → ℂ) {μ a b D : ℝ}
    (ha : 0 < a) (hμ : μ ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hk : Waves2 D μ F G) :
    ‖∫ x in orbShell a \ orbShell b, F (exileE x) - (poleVec G (exileE x) : ℂ)‖ ≤
      D * (2 * Real.pi^2) * ((b-a) + μ^2/2 * (a⁻¹^2-b⁻¹^2)) := by
  let I := orbShell a \ orbShell b
  have hsub : orbShell b ⊆ orbShell a := fun _ hx => ⟨lt_of_le_of_lt hab hx.1, hx.2⟩
  have hmeas : MeasurableSet I := shell_meas.diff shell_meas
  have hi (n : ℕ) : IntegrableOn (fun x : Gaia => (‖x‖^n)⁻¹) (orbShell a) volume := by
    simpa using geoS ha (fun _ => 1) continuous_const n
  have hsmall (n : ℕ) := (hi n).mono_set (Set.sdiff_subset (s := orbShell a) (t := orbShell b))
  let M (x : Gaia) := D * (‖x‖^3)⁻¹
  let P (x : Gaia) := (D*μ^2) * (‖x‖^6)⁻¹
  have hM : IntegrableOn M I volume := (hsmall 3).const_mul _
  have hP : IntegrableOn P I volume := (hsmall 6).const_mul _
  have herr (x : Gaia) (hx : x ∈ I) :
      ‖F (exileE x) - (poleVec G (exileE x) : ℂ)‖ ≤ M x + P x := by
    have h := hk _ (cradleFront _ (shell_on hx.1)) (hμ.trans hx.1.1.le)
    exact h.trans_eq (by rw [div_eq_mul_inv, div_eq_mul_inv]; rfl)
  refine (norm_integral_le_of_norm_le (μ := volume.restrict I) (g := fun x => M x + P x)
    (hM.add hP) ((ae_restrict_mem hmeas).mono fun x hx => herr x hx)).trans_eq ?_
  rw [integral_add hM hP]
  unfold M P I
  rw [integral_const_mul, integral_const_mul,
    setIntegral_sdiff shell_meas (hi 3) hsub, setIntegral_sdiff shell_meas (hi 6) hsub,
    (peel_p a ha (hab.trans hb)).1, (peel_p b (ha.trans_le hab) hb).1,
    (peel_p a ha (hab.trans hb)).2, (peel_p b (ha.trans_le hab) hb).2]
  ring

/-- A fixed-ratio shell with the October mass regulator t³. -/
theorem double_shell_error (G : Gauge) (F : Track → ℂ) {t D : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (hb : 2*t^2 ≤ 1) (hk : Waves2 D (t^3) F G) :
    cartWeight * ‖∫ x in orbShell (t^2) \ orbShell (2*t^2),
      F (exileE x) - (poleVec G (exileE x) : ℂ)‖ ≤ 11*D*t^2/(64*Real.pi^2) := by
  have hf : t^3 ≤ t^2 := by nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht1)]
  have ha : 0 < t^2 := sq_pos_of_pos ht
  have h := shell_error G F ha hf (show t^2 ≤ 2*t^2 by linarith) hb hk
  refine (mul_le_mul_of_nonneg_left h cart_weight_pos.le).trans_eq ?_
  unfold cartWeight
  field_simp [ht.ne', Real.pi_ne_zero]
  ring

/-- Direction-resolved convergence on the inner sphere, before angular averaging. -/
theorem sphere_error (G : Gauge) (F : Track → ℂ) {t D : ℝ} (x : Gaia)
    (ht : 0 < t) (ht1 : t ≤ 1) (hx : ‖x‖ = t^2) (hk : Waves2 D (t^3) F G) :
    ‖x‖^4 * ‖F (exileE x) - (poleVec G (exileE x) : ℂ)‖ ≤ 2*D*t^2 := by
  have hle : ‖x‖ ≤ 1 := by rw [hx]; nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht1)]
  have hμ : t^3 ≤ ‖x‖ := by rw [hx]; nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht1)]
  have h := hk (exileE x) (cradleFront _ (orbs hle)) hμ
  have hf : flay (exileE x) = ‖x‖ := rfl
  rw [hf] at h
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg (norm_nonneg x) 4)).trans_eq ?_
  rw [hx]
  field_simp [ht.ne']
  ring

/-- The constant is uniform over the source's admissible pure-gauge records. -/
theorem pure_records {G : Gauge} {V : Jar G} {η C ε : ℝ}
    (fees : V.fees η C) (grey : V.grey) (he : 0 < ε) (hη : 0 < η)
    (simple : G.Simple) (D A : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (p : Orion V η D ε A) (t : ℝ),
      0 < t → t ≤ 1 → 2*t^2 ≤ 1 → p.μ = t^3 →
      let X := amena p.μ G (p.l.combine V |>.cast)
      cartWeight * ‖∫ x in orbShell (t^2) \ orbShell (2*t^2),
        keelRay X p.a (exileE x) - (poleVec G (exileE x) : ℂ)‖ ≤
        11*K*t^2/(64*Real.pi^2) := by
  obtain ⟨_, K, _, hK, records⟩ := astronomy fees grey he hη simple D A
  refine ⟨K, hK, ?_⟩
  intro p t ht ht1 hb hμ
  apply double_shell_error G _ ht ht1 hb
  simpa only [← hμ] using (records p).2

/-- Adding the transverse homogeneous adjoint Majorana trace cancels two angular monomials. -/
theorem combined_integrand (G : Gauge) (x : Gaia) :
    poleVec G (exileE x) +
      2*G.casimir*((‖x‖^4)⁻¹ -
        2*(opJen (springAx 0) x 2 + opJen (springAx 1) x 2) + 8*jetMix x 1 0) =
      -2*G.casimir*((‖x‖^4)⁻¹ + 2*opJen (springAx 0) x 2) := by
  unfold poleVec opJen jetMix
  simp only [springTouch]
  change 4*G.casimir*((x 1)^2/‖x‖^6 - 4*(x 1)^2*(x 0)^2/‖x‖^8 - (‖x‖^4)⁻¹) + _ = _
  ring

theorem combined_shell_at_one (G : Gauge) {μ : ℝ} (h : 0 < μ) (he : μ ≤ 1) :
    cartWeight * (∫ x in orbShell μ,
      -2*G.casimir*((‖x‖^4)⁻¹ + 2*opJen (springAx 0) x 2)) =
      -(3*G.casimir)/(8*Real.pi^2)*Real.log μ⁻¹ := by
  have hs : IntegrableOn (fun x : Gaia => (‖x‖^4)⁻¹) (orbShell μ) volume := by
    simpa using geoS h (fun _ => 1) continuous_const 4
  rw [integral_const_mul, integral_add hs ((joy_paid h (springAx 0) 2).const_mul 2), integral_const_mul]
  change cartWeight * (-2*G.casimir*(landX μ + 2*joyAx μ (springAx 0) 2)) = _
  rw [joy_two h 0, show landX μ = _ from polar_m μ h he]
  unfold cartWeight
  field_simp [Real.pi_ne_zero]
  ring

#print axioms pure_shell
#print axioms shell_error
#print axioms double_shell_error
#print axioms pure_records
#print axioms combined_integrand
#print axioms combined_shell_at_one
end YM.OctoberShell
