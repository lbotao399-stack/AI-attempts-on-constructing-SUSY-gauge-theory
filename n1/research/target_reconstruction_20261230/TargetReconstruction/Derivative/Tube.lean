import TargetReconstruction.WickClause.Tube

/-!
# Directional derivatives on the tube

A directional derivative of a holomorphic function of several variables is holomorphic along each line, by the Cauchy integral. So an identity between
a holomorphic function and a directional derivative of another one holds on `Paper.tube k` if it holds at the Euclidean points with decreasing times.
-/

namespace TargetReconstruction.Deriv
open Complex MeasureTheory Filter Set Paper Wick
open scoped Topology Interval
noncomputable section

/-- A directional derivative of a holomorphic function is holomorphic along holomorphic curves. -/
theorem differentiableOn_direction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} (hU : IsOpen U) {W : E → ℂ}
    (hW : DifferentiableOn ℂ W U) {p : ℂ → E} (hp : Differentiable ℂ p) (e : E) :
    DifferentiableOn ℂ (fun ζ => fderiv ℂ W (p ζ) e) (p ⁻¹' U) := by
  intro ζ₀ h₀
  let q : ℂ × ℂ → E := fun x => p x.1 + x.2 • e
  have cq : Continuous q := (hp.continuous.comp continuous_fst).add (continuous_snd.smul continuous_const)
  have nq : q ⁻¹' U ∈ 𝓝 (ζ₀,(0:ℂ)) := (hU.preimage cq).mem_nhds (by simpa [q] using h₀)
  obtain ⟨s, s0, hs⟩ := Metric.mem_nhds_iff.mp nq
  have mem : ∀ ζ ∈ Metric.ball ζ₀ s, ∀ ξ ∈ Metric.ball (0:ℂ) s, p ζ + ξ • e ∈ U := fun ζ hζ ξ hξ =>
    @hs (ζ,ξ) (by rw [← ball_prod_same]; exact ⟨hζ,hξ⟩)
  have r0 : 0 < s/2 := half_pos s0
  have circ : ∀ θ, circleMap 0 (s/2) θ ∈ Metric.ball (0:ℂ) s := fun θ =>
    Metric.closedBall_subset_ball (half_lt_self s0) (circleMap_mem_closedBall _ r0.le θ)
  have ne : ∀ θ, circleMap 0 (s/2) θ ≠ 0 := fun θ => circleMap_ne_center r0.ne'
  let F : ℂ → ℝ → ℂ := fun ζ θ => deriv (circleMap 0 (s/2)) θ * (((circleMap 0 (s/2) θ)^2)⁻¹ * W (p ζ + circleMap 0 (s/2) θ • e))
  have formula : ∀ ζ ∈ Metric.ball ζ₀ s, fderiv ℂ W (p ζ) e = (2 * Real.pi * I : ℂ)⁻¹ * ∫ θ in Icc 0 (2*Real.pi), F ζ θ := by
    intro ζ hζ
    have dl : HasDerivAt (fun ξ : ℂ => p ζ + ξ • e) e 0 := by
      simpa using ((hasDerivAt_id (0:ℂ)).smul_const e).const_add (p ζ)
    have m0 : p ζ + (0:ℂ) • e ∈ U := mem ζ hζ 0 (Metric.mem_ball_self s0)
    have d0 : HasDerivAt (fun ξ : ℂ => W (p ζ + ξ • e)) (fderiv ℂ W (p ζ) e) 0 := by
      have := ((hW.differentiableAt (hU.mem_nhds m0)).hasFDerivAt).comp_hasDerivAt (0:ℂ) dl
      rw [zero_smul, add_zero] at this; exact this
    have dd : DifferentiableOn ℂ (fun ξ : ℂ => W (p ζ + ξ • e)) (Metric.ball 0 s) :=
      hW.comp (by fun_prop) fun ξ hξ => mem ζ hζ ξ hξ
    have c := cderiv_eq_deriv Metric.isOpen_ball dd r0 (Metric.closedBall_subset_ball (half_lt_self s0))
    rw [← d0.deriv, ← c, cderiv, circleIntegral, intervalIntegral.integral_of_le (by positivity), integral_Icc_eq_integral_Ioc]
    simp only [F, sub_zero, smul_eq_mul]
  have holo : DifferentiableOn ℂ (fun ζ => ∫ θ in Icc 0 (2*Real.pi), F ζ θ) (Metric.ball ζ₀ s) := by
    refine differentiableOn_setIntegral isCompact_Icc Metric.isOpen_ball ?_ fun θ _ => ?_
    · have cW : ContinuousOn (fun x : ℂ × ℝ => W (p x.1 + circleMap 0 (s/2) x.2 • e)) (Metric.ball ζ₀ s ×ˢ Icc 0 (2*Real.pi)) :=
        hW.continuousOn.comp ((hp.continuous.comp continuous_fst).add
          (((continuous_circleMap 0 (s/2)).comp continuous_snd).smul continuous_const)).continuousOn fun x hx => mem _ hx.1 _ (circ _)
      have c1 : Continuous fun x : ℂ × ℝ => deriv (circleMap 0 (s/2)) x.2 := by
        simp only [deriv_circleMap]; exact ((continuous_circleMap 0 (s/2)).comp continuous_snd).mul continuous_const
      have c2 : Continuous fun x : ℂ × ℝ => ((circleMap 0 (s/2) x.2)^2)⁻¹ :=
        (((continuous_circleMap 0 (s/2)).comp continuous_snd).pow 2).inv₀ fun x => pow_ne_zero 2 (ne _)
      exact c1.continuousOn.mul (c2.continuousOn.mul cW)
    · exact ((hW.comp (hp.add_const _).differentiableOn fun ζ hζ => mem ζ hζ _ (circ θ)).const_mul _).const_mul _
  have b := Metric.ball_mem_nhds ζ₀ s0
  exact (((holo.differentiableAt b).const_mul _).congr_of_eventuallyEq
    (eventually_of_mem b formula)).differentiableWithinAt

variable {k : ℕ}

/-- The Euclidean points with decreasing times lie in the tube. -/
theorem euclidean_tube {y : Fin k → Space} (h : ∀ i j, i < j → y j 3 < y i 3) : euclidean y ∈ tube k := by
  refine mem_tube_of_time (fun i j ij => ?_) fun i j μ hμ => by simp [euclidean, hμ]
  have := h i j ij
  simp [euclidean]; linarith

theorem isOpen_decreasing : IsOpen {y : Fin k → Space | ∀ i j, i < j → y j 3 < y i 3} := by
  simp only [setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
    isOpen_lt (by fun_prop) (by fun_prop)

/-- A directional derivative that agrees with a holomorphic function at the Euclidean points with decreasing times agrees with it on the tube. -/
theorem direction_eq {W W' : (Fin k → Fin 4 → ℂ) → ℂ} (hW : DifferentiableOn ℂ W (tube k)) (hW' : DifferentiableOn ℂ W' (tube k))
    (e : Fin k → Fin 4 → ℂ) (h : ∀ y : Fin k → Space, (∀ i j, i < j → y j 3 < y i 3) → fderiv ℂ W (euclidean y) e = W' (euclidean y)) :
    ∀ z ∈ tube k, fderiv ℂ W z e = W' z := by
  intro z hz
  let a : Fin k → Space := fun j => WithLp.toLp 2 fun μ => if μ = 3 then -(z j 3).im else (z j μ).re
  let b : Fin k → Space := fun j => WithLp.toLp 2 fun μ => if μ = 3 then (z j 3).re else (z j μ).im
  let p : ℂ → Fin k → Fin 4 → ℂ := fun ζ => euclidean a + ζ • euclidean b
  have real : ∀ t : ℝ, p t = euclidean (a + t • b) := by
    intro t; funext j μ
    by_cases hμ : μ = 3
    · subst hμ; simp [p, euclidean]; ring
    · simp [p, euclidean, hμ]
  have pi : p I = z := by
    funext j μ
    by_cases hμ : μ = 3
    · subst hμ; apply Complex.ext <;> simp [p, euclidean, a, b]
    · apply Complex.ext <;> simp [p, euclidean, a, b, hμ]
  have dp : Differentiable ℂ p := by fun_prop
  have cv : Convex ℝ (p ⁻¹' tube k) := by
    intro ζ hζ ξ hξ s t s0 t0 st
    have h := convex_tube hζ hξ s0 t0 st
    have e : p (s • ζ + t • ξ) = s • p ζ + t • p ξ := by
      funext j μ
      have st' : (s:ℂ) + t = 1 := by exact_mod_cast st
      simp only [p, Pi.add_apply, Pi.smul_apply, real_smul, smul_eq_mul]
      linear_combination (-(euclidean a j μ)) * st'
    rw [mem_preimage, e]; exact h
  have ha : ∀ i j, i < j → a j 3 < a i 3 := by
    intro i j ij
    have := (hz i j ij).1
    simp only [sub_im] at this
    simp [a]; linarith
  have m0 : (0:ℂ) ∈ p ⁻¹' tube k := by
    have := real 0
    rw [ofReal_zero, zero_smul, add_zero] at this
    rw [mem_preimage, this]; exact euclidean_tube ha
  have op : IsOpen (p ⁻¹' tube k) := isOpen_tube.preimage dp.continuous
  let φ : ℂ → ℂ := fun ζ => fderiv ℂ W (p ζ) e - W' (p ζ)
  have dφ : DifferentiableOn ℂ φ (p ⁻¹' tube k) :=
    (differentiableOn_direction isOpen_tube hW dp e).sub (hW'.comp dp.differentiableOn fun _ h => h)
  have ev : ∀ᶠ t : ℝ in 𝓝 0, φ t = 0 := by
    have c : Continuous fun t : ℝ => a + t • b := by fun_prop
    have := (isOpen_decreasing.preimage c).mem_nhds (show (0:ℝ) ∈ _ by simpa using ha)
    refine eventually_of_mem this fun t ht => ?_
    simp only [φ, real]; exact sub_eq_zero.mpr (h _ ht)
  have tn : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_mem_nhdsWithin.mono fun t ht => by simpa using ht⟩
    simpa using (continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have := (dφ.analyticOnNhd op).eqOn_zero_of_preconnected_of_frequently_eq_zero cv.isPreconnected m0
    (tn.frequently (ev.filter_mono nhdsWithin_le_nhds).frequently) (show I ∈ _ by rw [mem_preimage, pi]; exact hz)
  simpa only [φ, pi, Pi.zero_apply, sub_eq_zero] using this

end
end TargetReconstruction.Deriv
