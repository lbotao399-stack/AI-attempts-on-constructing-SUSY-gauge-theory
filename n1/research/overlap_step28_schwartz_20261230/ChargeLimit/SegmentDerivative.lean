import ChargeLimit.SegmentIntegral

/-! A local integral remainder estimate. The path is real, the
candidate derivative is complex-linear. The conclusion is complex
Fréchet differentiability, in every direction at once. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.Tubes
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U : Set E} {x : E} {f : E → ℂ} {D : E → E →L[ℂ] ℂ}

theorem segment_derivative (hx : U ∈ 𝓝 x) (hc : ContinuousAt D x)
    (hd : ∀ h : E, (∀ t ∈ Icc (0:ℝ) 1, x + t • h ∈ U) →
      f (x+h) - f x = ∫ t in (0:ℝ)..1, D (x + t • h) h)
    (hD : ContinuousOn D U) : HasFDerivAt f (D x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  have hn : ∀ᶠ y in 𝓝 x, y ∈ U ∧ ‖D y - D x‖ < ε := by
    filter_upwards [hx,hc (Metric.ball_mem_nhds (D x) hε)] with y hy hh
    exact ⟨hy,by rw [← dist_eq_norm]; exact hh⟩
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp hn
  filter_upwards [Metric.ball_mem_nhds (0:E) hr] with h h0
  have hs (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      x + t • h ∈ U ∧ ‖D (x + t • h) - D x‖ < ε := by
    apply hh
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt
      (by simpa [Metric.mem_ball] using h0)
  have hm : MapsTo (fun t : ℝ => x + t • h) (Icc 0 1) U := fun t ht => (hs t ht).1
  have hi : IntervalIntegrable (fun t : ℝ => D (x + t • h) h) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact (ContinuousLinearMap.apply ℂ ℂ h).continuous.comp_continuousOn
      (hD.comp (by fun_prop) hm)
  rw [hd h (fun t ht => (hs t ht).1)]
  have he : (∫ _t in (0:ℝ)..1, D x h) = D x h := by simp
  conv_lhs => arg 1; rhs; rw [← he]
  rw [← intervalIntegral.integral_sub hi intervalIntegrable_const]
  have hb : ∀ t ∈ uIoc (0:ℝ) 1, ‖D (x + t • h) h - D x h‖ ≤ ε * ‖h‖ := by
    rw [uIoc_of_le zero_le_one]
    intro t ht
    exact ((D (x+t • h) - D x).le_opNorm h).trans (mul_le_mul_of_nonneg_right
      (hs t ⟨ht.1.le,ht.2⟩).2.le (norm_nonneg _))
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun t => D (x + t • h) h - D x h) hb

end ChargeLimit.Tubes
