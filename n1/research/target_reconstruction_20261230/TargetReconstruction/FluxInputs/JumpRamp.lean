import TargetReconstruction.FluxInputs.Points
import TargetReconstruction.Derivative.Tube
open Complex MeasureTheory Filter Set Paper Function
open scoped Topology ContDiff
noncomputable section
namespace TargetReconstruction.Flux.Jump

open Real

def rise (a b t : ℝ) := smoothTransition ((t-a)/(b-a))

variable {a b : ℝ}

/-- A smooth monotone ramp. -/
theorem rise_smooth (a b : ℝ) : ContDiff ℝ ∞ (rise a b) :=
  smoothTransition.contDiff.comp (by fun_prop)

/-- The ramp vanishes before its lower endpoint. -/
theorem rise_lo (h : a < b) {t} (ht : t ≤ a) : rise a b t = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- The ramp is one beyond its upper endpoint. -/
theorem rise_hi (h : a < b) {t} (ht : b ≤ t) : rise a b t = 1 :=
  smoothTransition.one_of_one_le ((le_div_iff₀ (by linarith : 0 < b-a)).mpr (by linarith))

/-- The derivative of a rising ramp is nonnegative. -/
theorem rise_deriv (h : a < b) (t : ℝ) : 0 ≤ deriv (rise a b) t := by
  have hm : Monotone (rise a b) :=
    fun _ _ h' => smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by linarith))
  exact hm.deriv_nonneg

/-- The derivative vanishes where the function is locally constant. -/
theorem deriv_zero_near {f : ℝ → ℝ} {c t : ℝ} (h : ∀ᶠ x in 𝓝 t, f x = c) :
    deriv f t = 0 := by
  rw [EventuallyEq.deriv_eq (show f =ᶠ[𝓝 t] fun _ => c from h)]
  simp

/-- The ramp derivative is supported between its endpoints. -/
theorem rise_supp (h : a < b) : tsupport (deriv (rise a b)) ⊆ Icc a b := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  by_contra hn
  apply ht
  rcases not_and_or.mp (show ¬(a ≤ t ∧ t ≤ b) from hn) with l|r
  · exact deriv_zero_near ((gt_mem_nhds (lt_of_not_ge l) : Iio a ∈ 𝓝 t) |>
      fun u => eventually_of_mem u (fun _ h' => rise_lo h (le_of_lt h')))
  · exact deriv_zero_near (eventually_of_mem (lt_mem_nhds (lt_of_not_ge r))
      (fun _ h' => rise_hi h (le_of_lt h')))

/-- The derivative gives a nonnegative weight of integral one. -/
theorem rise_mass (h : a < b) : ∫ t, deriv (rise a b) t = 1 := by
  have hc := (rise_smooth a b).continuous_deriv (by simp)
  have e := intervalIntegral.integral_deriv_eq_sub
    (fun x _ => (rise_smooth a b).differentiable (by simp) x)
    (hc.intervalIntegrable a b)
  rw [intervalIntegral.integral_of_le h.le, ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht =>
      image_eq_zero_of_notMem_tsupport (mt (@rise_supp a b h t) ht)),
    rise_hi h le_rfl, rise_lo h le_rfl, sub_zero] at e
  exact e

/-- A continuous weight needs continuity of the other factor only on its support. -/
theorem weighted_cont {g : ℝ → ℂ} {f : ℝ → ℝ} (hf : Continuous f)
    (hg : ∀ t ∈ tsupport f, ContinuousAt g t) :
    Continuous fun t => (f t : ℂ) * g t := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases h : t ∈ tsupport f
  · exact (hf.continuousAt.ofReal).mul (hg t h)
  · refine (continuousAt_const (y:=(0:ℂ))).congr ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with t ht
    simp [show f t = 0 from ht]

/-- The weighted product is integrable for compactly supported weights. -/
theorem weighted_int {g : ℝ → ℂ} {f : ℝ → ℝ} (hf : Continuous f)
    (hk : HasCompactSupport f) (hg : ∀ t ∈ tsupport f, ContinuousAt g t) :
    Integrable fun t => (f t : ℂ) * g t :=
  (weighted_cont hf hg).integrable_of_hasCompactSupport
    ((hk.comp_left (g := fun x : ℝ => (x:ℂ)) ofReal_zero).mul_right)

/-- A ramp average is close to any value approximating the integrand on its support. -/
theorem rise_approx (h : a < b) {g : ℝ → ℂ} {v : ℂ} {η : ℝ}
    (hc : ∀ t ∈ Icc a b, ContinuousAt g t) (he : ∀ t ∈ Icc a b, ‖g t - v‖ ≤ η) :
    ‖(∫ t, ((deriv (rise a b) t : ℝ) : ℂ) * g t) - v‖ ≤ η := by
  have c := (rise_smooth a b).continuous_deriv (by simp)
  have k : HasCompactSupport (deriv (rise a b)) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (subset_closure.trans (rise_supp h))
  have d := c.integrable_of_hasCompactSupport (μ:=volume) k
  have eq : ∫ t, ((deriv (rise a b) t : ℝ) : ℂ) * v = v := by
    rw [integral_mul_const, integral_complex_ofReal, rise_mass h]; simp
  have hd := norm_integral_le_of_norm_le (f:=fun t => ((deriv (rise a b) t : ℝ) : ℂ) * g t -
    ((deriv (rise a b) t : ℝ) : ℂ) * v) (d.mul_const η) (ae_of_all _ fun t => by
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (rise_deriv h t)]
      by_cases ht : t ∈ tsupport (deriv (rise a b))
      · exact mul_le_mul_of_nonneg_left (he t (rise_supp h ht)) (rise_deriv h t)
      · simp [image_eq_zero_of_notMem_tsupport ht])
  erw [integral_sub (weighted_int c k (fun t ht => hc t (rise_supp h ht)))
      (d.ofReal.mul_const v), eq, integral_mul_const, rise_mass h, one_mul] at hd
  exact hd


end TargetReconstruction.Flux.Jump
end
