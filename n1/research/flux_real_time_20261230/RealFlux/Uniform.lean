import RealFlux.Core

/-! # The limit of the commutator

The error of `commutator` goes to zero uniformly in the time and in the cutoff function. So the commutator of a smeared charge with a smeared
field has a limit, and the limit is the flux. -/

noncomputable section

open scoped Topology ContDiff
open MeasureTheory Filter Set Function Complex

namespace RealFlux

variable {γ : Fin 4 → Pt → ℂ} {wp wm : ℂ → X3 → ℂ} {E : Fin 3 → ℂ → X3 → ℂ}

/-- The commutator of the cut charge at the time `t`, with the regulator `e`. -/
def comm (wp wm : ℂ → X3 → ℂ) (ψ : X3 → ℂ) (e t : ℝ) : ℂ :=
  (∫ x, wp (t + e * I) x * ψ x) - ∫ x, wm (t - e * I) x * ψ x

/-- The difference of the Euclidean charges on the slices `e` and `-e`. -/
def jump (γ : Fin 4 → Pt → ℂ) (χ : X3 → ℂ) (e : ℝ) : ℂ := ∫ x, χ x * (γ 0 (e, x) - γ 0 (-e, x))

theorem uniform_small (hγ : Current γ) (h : Sides γ wp wm E) {S : Set X3} (hS : IsCompact S) {R T : ℝ} (hR : 0 < R) (hT : T < R)
    {η : ℝ} (hη : 0 < η) : ∃ e₀ > 0, ∀ e : ℝ, 0 < e → e < e₀ → ∀ x ∈ shell S R,
      ‖γ 0 (e, x) - γ 0 (-e, x)‖ ≤ η ∧ ∀ t : ℝ, |t| ≤ T → ∀ k, ‖E k (t + e * I) x - E k (t - e * I) x‖ ≤ η := by
  have cS := shell_compact hS R
  let K0 : Set (ℝ × X3) := Icc (-1) 1 ×ˢ shell S R
  let K1 : Set ((ℝ × ℝ) × X3) := (Icc (-T) T ×ˢ Icc (-1) 1) ×ˢ shell S R
  have u0 : UniformContinuousOn (γ 0) K0 := (isCompact_Icc.prod cS).uniformContinuousOn_of_continuous fun p hp =>
    (hγ.at 0 (p := p) fun e => r3_ne (hR.trans_le hp.2.2) (by simp [e])).continuousAt.continuousWithinAt
  have u1 : ∀ k, UniformContinuousOn (fun q : (ℝ × ℝ) × X3 => E k (q.1.1 + q.1.2 * I) q.2) K1 := fun k => by
    refine ((isCompact_Icc.prod isCompact_Icc).prod cS).uniformContinuousOn_of_continuous ?_
    refine (h.E_cont k).comp (f := fun q : (ℝ × ℝ) × X3 => ((q.1.1 + q.1.2 * I : ℂ), q.2)) (by fun_prop) fun q hq => ?_
    have a : |q.1.1| ≤ T := abs_le.2 hq.1.1
    simpa using (a.trans_lt hT).trans_le hq.2.2
  obtain ⟨d0, d0p, h0⟩ := Metric.uniformContinuousOn_iff.1 u0 η hη
  choose d dp hd using fun k => Metric.uniformContinuousOn_iff.1 (u1 k) η hη
  obtain ⟨d', d'p, hd'⟩ : ∃ d' > 0, ∀ k, d' ≤ d k :=
    ⟨min (d 0) (min (d 1) (d 2)), by simp [dp], fun k => by fin_cases k <;> simp⟩
  refine ⟨min 1 (min (d0 / 2) (d' / 2)), by positivity, fun e e0 he x hx => ?_⟩
  have e1 : e < 1 := he.trans_le (min_le_left _ _)
  have e2 : e < d0 / 2 := he.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have e3 : e < d' / 2 := he.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have m1 : e ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, e1.le⟩
  have m2 : -e ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have far : dist e (-e) = 2 * e := by rw [Real.dist_eq, abs_of_pos (by linarith)]; ring
  refine ⟨?_, fun t ht k => ?_⟩
  · rw [← dist_eq_norm]
    exact (h0 (e, x) ⟨m1, hx⟩ (-e, x) ⟨m2, hx⟩ (by rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, far]; linarith)).le
  · have := hd k ((t, e), x) ⟨⟨abs_le.1 ht, m1⟩, hx⟩ ((t, -e), x) ⟨⟨abs_le.1 ht, m2⟩, hx⟩ (by
      rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, max_eq_right dist_nonneg, max_eq_left dist_nonneg, far]
      linarith [hd' k])
    rw [dist_eq_norm] at this
    have sg : (t + ((-e : ℝ) : ℂ) * I : ℂ) = t - e * I := by push_cast; ring
    simp only [sg] at this
    exact this.le

/-- The commutator with a cutoff function `ψ` is the value of `ψ` near the origin times the jump. -/
theorem comm_bound (hγ : Current γ) (h : Sides γ wp wm E) {S : Set X3} (hS : IsCompact S) {R T : ℝ} (hR : 0 < R) (hT : T < R)
    {χ : X3 → ℂ} (hχ : Cut S R χ 1) (χ1 : ∀ x, ‖χ x‖ ≤ 1) {η : ℝ} (hη : 0 < η) :
    ∃ e₀ > 0, ∀ e : ℝ, 0 < e → e < e₀ → ∀ (ψ : X3 → ℂ) (c : ℂ) (M : ℝ), Cut S R ψ c → (∀ x, ‖ψ x‖ ≤ M) →
      (∀ x k, ‖fderiv ℝ ψ x (Pi.single k 1)‖ ≤ M) → ∀ t : ℝ, |t| ≤ T → ‖comm wp wm ψ e t - c * jump γ χ e‖ ≤ M * η := by
  have cS := shell_compact hS R
  set V : ℝ := volume.real (shell S R) with hV
  have V0 : 0 ≤ V := measureReal_nonneg
  by_cases hT0 : 0 ≤ T
  swap
  · exact ⟨1, one_pos, fun e _ _ ψ c M _ _ _ t ht => absurd ((abs_nonneg t).trans ht) hT0⟩
  obtain ⟨e₀, e₀p, H⟩ := uniform_small hγ h hS hR hT (η := η / (2 * V + 3 * V * T + 1)) (by positivity)
  set θ := η / (2 * V + 3 * V * T + 1) with hθ
  have θ0 : 0 < θ := by positivity
  have hθ' : (2 * V + 3 * V * T) * θ ≤ η := by
    rw [hθ, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨e₀, e₀p, fun e e0 he ψ c M hψ bψ dψ t ht => ?_⟩
  have M0 : 0 ≤ M := (norm_nonneg _).trans (bψ 0)
  have cM : ‖c‖ ≤ M := by rw [← hψ.inner 0 (by rw [r3_zero]; exact hR.le)]; exact bψ 0
  have tR := ht.trans_lt hT
  have cont : ∀ s : ℝ, s ≠ 0 → Continuous fun x : X3 => γ 0 (s, x) := fun s hs =>
    continuous_iff_continuousAt.2 fun x => ((hγ.at 0 (ne_of_time (p := (s, x)) hs)).continuousAt.comp (f := fun x => (s, x)) (by fun_prop))
  have int : ∀ (s : ℝ) (φ : X3 → ℂ) (c : ℂ), s ≠ 0 → Cut S R φ c → Integrable fun x => γ 0 (s, x) * φ x := fun s φ c hs hφ =>
    ((cont s hs).mul hφ.smooth.continuous).integrable_of_hasCompactSupport (HasCompactSupport.intro hS fun x hx => by simp [hφ.off x hx])
  have first : ((∫ x, γ 0 (e, x) * ψ x) - ∫ x, γ 0 (-e, x) * ψ x) - c * jump γ χ e =
      ∫ x in shell S R, (ψ x - c * χ x) * (γ 0 (e, x) - γ 0 (-e, x)) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := shell S R)]
    · unfold jump
      rw [← integral_const_mul, ← integral_sub (int e ψ c e0.ne' hψ) (int (-e) ψ c (by linarith) hψ), ← integral_sub]
      · exact integral_congr_ae (Eventually.of_forall fun x => by ring)
      · exact (int e ψ c e0.ne' hψ).sub (int (-e) ψ c (by linarith) hψ)
      · refine (((int e χ 1 e0.ne' hχ).sub (int (-e) χ 1 (by linarith) hχ)).const_mul c).congr (Eventually.of_forall fun x => ?_)
        simp only [Pi.sub_apply]; ring
    · intro x hx
      by_cases h' : x ∈ S
      · have : r3 x ≤ R := (not_le.1 fun q => hx ⟨h', q⟩).le
        rw [hψ.inner x this, hχ.inner x this]; ring
      · rw [hψ.off x h', hχ.off x h']; ring
  have b1 : ‖∫ x in shell S R, (ψ x - c * χ x) * (γ 0 (e, x) - γ 0 (-e, x))‖ ≤ 2 * M * θ * V := by
    refine norm_setIntegral_le_of_norm_le_const cS.measure_lt_top fun x hx => ?_
    rw [norm_mul]
    refine mul_le_mul ?_ (H e e0 he x hx).1 (norm_nonneg _) (by positivity)
    calc _ ≤ ‖ψ x‖ + ‖c * χ x‖ := norm_sub_le _ _
      _ ≤ M + M * 1 := add_le_add (bψ x) (by rw [norm_mul]; exact mul_le_mul cM (χ1 x) (norm_nonneg _) M0)
      _ = 2 * M := by ring
  have cd : ∀ k : Fin 3, Continuous fun x => fderiv ℝ ψ x (Pi.single k 1) := fun k =>
    (hψ.smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have b2 : ∀ v : ℝ, |v| ≤ T → ‖edge E ψ (shell S R) (v + e * I) - edge E ψ (shell S R) (v - e * I)‖ ≤ 3 * M * θ * V := fun v hv => by
    have ii : ∀ u : ℝ, IntegrableOn (fun x => ∑ k : Fin 3, E k (v + u * I) x * fderiv ℝ ψ x (Pi.single k 1)) (shell S R) := fun u => by
      refine ContinuousOn.integrableOn_compact cS ?_
      refine continuousOn_finset_sum _ fun k _ => ContinuousOn.mul ?_ (cd k).continuousOn
      refine (h.E_cont k).comp (f := fun x : X3 => ((v + u * I : ℂ), x)) (by fun_prop) fun x hx => ?_
      simpa using (hv.trans_lt hT).trans_le hx.2
    have sg : (v - e * I : ℂ) = v + ((-e : ℝ) : ℂ) * I := by push_cast; ring
    unfold edge
    rw [sg, ← integral_sub (ii e) (ii (-e))]
    refine norm_setIntegral_le_of_norm_le_const cS.measure_lt_top fun x hx => ?_
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _k : Fin 3, M * θ := Finset.sum_le_sum fun k _ => by
          rw [← sub_mul, norm_mul, mul_comm, ← sg]
          exact mul_le_mul (dψ x k) ((H e e0 he x hx).2 v hv k) (norm_nonneg _) M0
      _ = 3 * M * θ := by simp; ring
  have b3 : ‖∫ v in (0 : ℝ)..t, -I * (edge E ψ (shell S R) (v + e * I) - edge E ψ (shell S R) (v - e * I))‖ ≤ 3 * M * θ * V * T := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 3 * M * θ * V) fun v hv => ?_).trans ?_
    · rw [norm_mul, norm_neg, norm_I, one_mul]
      refine b2 v ?_
      have := abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hv)
      simp only [sub_zero] at this
      exact this.trans ht
    · rw [sub_zero]; exact mul_le_mul_of_nonneg_left ht (by positivity)
  unfold comm
  rw [commutator hγ h hS hψ hR e0 tR, add_sub_right_comm, first]
  calc _ ≤ 2 * M * θ * V + 3 * M * θ * V * T := (norm_add_le _ _).trans (add_le_add b1 b3)
    _ = M * ((2 * V + 3 * V * T) * θ) := by ring
    _ ≤ M * η := mul_le_mul_of_nonneg_left hθ' M0

end RealFlux
