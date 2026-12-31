import ChargeLimit.FlowCharacter

/-! Automatic differentiability of a continuous complex character
of the real additive group. Integrate it across a short interval
where the primitive does not vanish. -/
noncomputable section
open Paper Filter MeasureTheory Set Complex WeakDual
open scoped Topology InnerProductSpace SchwartzMap FourierTransform ContDiff
namespace ChargeLimit.Heat
open Spectral
namespace ScalarStep
variable {s t : ℝ}

variable {g : ℝ → ℂ}

theorem differentiable (hc : Continuous g) (hu : g 0 = 1)
    (ha : ∀ x y, g (x+y) = g x * g y) : Differentiable ℝ g := by
  let F := fun b : ℝ => ∫ x in (0:ℝ)..b, g x
  have hf (b : ℝ) : HasDerivAt F (g b) b :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 b)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  obtain ⟨b,hb⟩ := ((hf 0).eventually_ne (c:=0) (by rw [hu]; exact one_ne_zero)).exists
  have hd : Differentiable ℝ F := fun x => (hf x).differentiableAt
  have he : g = fun r => (F (b+r) - F r) / F b := by
    funext r
    apply (eq_div_iff hb).mpr
    have hi : F r + (∫ x in r..b+r, g x) = F (b+r) :=
      intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _)
    rw [← hi,add_sub_cancel_left]
    have hs := intervalIntegral.integral_comp_add_right (a:=0) (b:=b) g r
    rw [zero_add] at hs
    rw [← hs]
    simp_rw [ha,intervalIntegral.integral_mul_const]
    exact mul_comm _ _
  rw [he]
  fun_prop

lemma oscillating {r : ℝ} :
    HasDerivAt (fun s : ℝ => exp (I * r * s)) (I * r) 0 := by
  simpa using (((hasDerivAt_id' (0:ℝ)).ofReal_comp).const_mul (I * r)).cexp

lemma scalar_unique {r u : ℝ}
    (h : ∀ t : ℝ, exp (I * r * t) = exp (I * u * t)) : r = u := by
  have hd := oscillating (r:=r)
  simp_rw [h] at hd
  exact ofReal_injective (mul_left_cancel₀ I_ne_zero (hd.unique oscillating))

lemma slope_bound {d : ℂ} {M : ℝ} (hu : g 0 = 1) (hd : HasDerivAt g d 0)
    (h : ∀ r : ℝ, 0 < r → ‖g r - 1‖ ≤ Real.exp (r * M) - 1) : ‖d‖ ≤ M := by
  have hx : HasDerivAt (fun r => Real.exp (r*M)) M 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const M).exp
  refine le_of_tendsto_of_tendsto hd.tendsto_slope_zero_right.norm
    hx.tendsto_slope_zero_right ?_
  filter_upwards [eventually_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  rw [zero_add,hu,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr'),
    smul_eq_mul,zero_mul,Real.exp_zero]
  exact mul_le_mul_of_nonneg_left (h r hr) (by positivity)

end ScalarStep
end ChargeLimit.Heat
