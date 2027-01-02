import LorentzSmear
import ChargeTimePrimitive

/-! # Compact potential for the Lorentz-transformed time profile -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Paper
open Filter MeasureTheory Matrix
open scoped Topology SchwartzMap ContDiff
noncomputable section
local notation "Spin" => SpecialLinearGroup (Fin 2) ℂ
local notation "η" => chargeTimeBump.normed volume

private theorem lorentz_time_support {s : ℝ} (hs : η s ≠ 0) : -2 < s ∧ s < 2 := by
  have h : s ∈ Function.support η := hs
  rw [chargeTimeBump.support_normed_eq,Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at h
  exact abs_lt.mp h

private theorem lorentz_time_primitive :
    ∃ p : ℝ → ℝ, ContDiff ℝ ∞ p ∧ (∀ s, HasDerivAt p (η s) s) ∧
      (∀ s, 2 < s → p s = 1) ∧ (∀ s, s < -2 → p s = 0) := by
  let p (s : ℝ) := ∫ r in (-2)..s, η r
  have hc : Continuous η := (show ContDiff ℝ ∞ η from chargeTimeBump.contDiff_normed).continuous
  have hd (s : ℝ) : HasDerivAt p (η s) s :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  refine ⟨p,?_,hd,?_,?_⟩
  · rw [contDiff_infty_iff_deriv]
    exact ⟨fun x => (hd x).differentiableAt,
      (funext fun x => (hd x).deriv).symm ▸ chargeTimeBump.contDiff_normed⟩
  · intro s hs
    have hs' : Function.support η ⊆ Set.Ioc (-2) s :=
      fun _ hx => ⟨(lorentz_time_support hx).1,(lorentz_time_support hx).2.le.trans hs.le⟩
    exact (intervalIntegral.integral_eq_integral_of_support_subset hs').trans
      chargeTimeBump.integral_normed
  · intro s hs
    unfold p
    rw [intervalIntegral.integral_symm,intervalIntegral.integral_of_le hs.le]
    apply neg_eq_zero.mpr
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro r hr
    by_contra h
    exact (lorentz_time_support h).1.not_ge hr.2

private def timeChange (a : Space) (A : Spin) (p : ℝ → ℝ) (x : Space) : ℂ :=
  ((p ((lorentzEquiv A).symm (x-a) 3) - p (x 3):ℝ):ℂ)

private theorem timeChange_smooth (a : Space) (A : Spin) {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ (timeChange a A p) := by
  let t : Space →L[ℝ] ℝ := EuclideanSpace.proj 3
  exact Complex.ofRealCLM.contDiff.comp
    ((hp.comp (t.contDiff.comp ((lorentzEquiv A).symm.contDiff.comp
      (contDiff_id.sub contDiff_const)))).sub (hp.comp t.contDiff))

private theorem timeChange_derivative (a : Space) (A : Spin) {p : ℝ → ℝ}
    (hd : ∀ s, HasDerivAt p (η s) s) (x : Space) (μ : Fin 4) :
    fderiv ℝ (timeChange a A p) x (EuclideanSpace.single μ 1) =
      (((lorentzEquiv A).symm (EuclideanSpace.single μ 1) 3 : ℝ) : ℂ) *
        (η ((lorentzEquiv A).symm (x-a) 3):ℂ) -
      (if μ = 3 then (η (x 3):ℂ) else 0) := by
  let t : Space →L[ℝ] ℝ := EuclideanSpace.proj 3
  let u := t.comp (lorentzEquiv A).symm.toContinuousLinearMap
  have hu : HasFDerivAt (fun y : Space => u (y-a)) u x := by
    have hf := u.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const a)
    exact hf
  have he := Complex.ofRealCLM.hasFDerivAt.comp x
    (((hd (u (x-a))).comp_hasFDerivAt x hu).sub
      ((hd (t x)).comp_hasFDerivAt x t.hasFDerivAt))
  change HasFDerivAt (timeChange a A p) _ x at he
  rw [he.fderiv,ContinuousLinearMap.comp_apply,_root_.sub_apply,
    _root_.smul_apply,_root_.smul_apply,smul_eq_mul,smul_eq_mul]
  change ((η (u (x-a)) * u (EuclideanSpace.single μ 1) -
    η (t x) * (EuclideanSpace.single μ (1:ℝ)) 3 : ℝ):ℂ) = _
  rw [mul_comm,Complex.ofReal_sub,Complex.ofReal_mul]
  by_cases h : μ = 3
  · subst μ
    simp
    rfl
  · simp [h,Ne.symm h]
    rfl

private def timeRegion (a : Space) (A : Spin) (M : ℝ) : Set Space :=
  {x | ‖x‖ < M ∨ (2 < (lorentzEquiv A).symm (x-a) 3 ∧ 2 < x 3) ∨
    ((lorentzEquiv A).symm (x-a) 3 < -2 ∧ x 3 < -2)}

private theorem timeRegion_open (a : Space) (A : Spin) (M : ℝ) :
    IsOpen (timeRegion a A M) := by
  have ht : Continuous (fun x : Space => x 3) :=
    (EuclideanSpace.proj 3 : Space →L[ℝ] ℝ).continuous
  have hu : Continuous (fun x : Space => (lorentzEquiv A).symm (x-a) 3) :=
    ht.comp ((lorentzEquiv A).symm.continuous.comp (continuous_id.sub continuous_const))
  unfold timeRegion
  simp only [Set.setOf_or,Set.setOf_and]
  exact (isOpen_lt continuous_norm continuous_const).union
    (((isOpen_lt continuous_const hu).inter (isOpen_lt continuous_const ht)).union
      ((isOpen_lt hu continuous_const).inter (isOpen_lt ht continuous_const)))

private theorem chargeSequence_time_eq (R : ℕ) (x : Space)
    (hx : ‖x‖ ≤ (R:ℝ)+1 ∨ 2 < x 3 ∨ x 3 < -2) :
    chargeSequence R x = (η (x 3):ℂ) := by
  rcases hx with h|h
  · exact chargeSequence_plateau R x fun i => (PiLp.norm_apply_le x i.castSucc).trans h
  have hz : η (x 3) = 0 := by
    by_contra hn
    rcases h with h|h
    · exact h.not_ge (lorentz_time_support hn).2.le
    · exact h.not_ge (lorentz_time_support hn).1.le
  rw [chargeSequence_apply,hz,Complex.ofReal_zero,zero_mul]

/-- The same smooth compact primitive works for all large radii.
Only the causal geometry of the set K is assumed. -/
theorem lorentz_charge_primitive_fixed (a : Space) (A : Spin) (M : ℝ) (K : Set Space)
    (hK : ∀ x ∈ K, ‖x‖ < M ∨ (2 < (lorentzEquiv A).symm (x-a) 3 ∧ 2 < x 3) ∨
      ((lorentzEquiv A).symm (x-a) 3 < -2 ∧ x 3 < -2)) :
    ∃ f : 𝓢(Space,ℂ), ∀ᶠ R in atTop, ∀ μ : Fin 4, ∀ x ∈ K, ∀ᶠ y in 𝓝 x,
      fderiv ℝ f y (EuclideanSpace.single μ 1) =
        (((lorentzEquiv A).symm (EuclideanSpace.single μ 1) 3 : ℝ) : ℂ) *
          poincareSmear a A (chargeSequence R) y -
        (if μ = 3 then chargeSequence R y else 0) := by
  obtain ⟨p,hp,hd,hhi,hlo⟩ := lorentz_time_primitive
  let b : ContDiffBump (0:Space) :=
    ⟨|M|+1,|M|+2,by positivity,by linarith⟩
  let G := timeChange a A p
  have hG : ContDiff ℝ ∞ G := timeChange_smooth a A hp
  have hb : HasCompactSupport (⇑b • G) := b.hasCompactSupport.smul_right
  let f := hb.toSchwartzMap (b.contDiff.smul hG)
  have he (x : Space) (hx : x ∈ timeRegion a A M) : f x = G x := by
    change b x • G x = G x
    rcases hx with hx|⟨h1,h2⟩|⟨h1,h2⟩
    · rw [b.one_of_mem_closedBall,one_smul]
      rw [Metric.mem_closedBall,dist_zero_right]
      exact hx.le.trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))
    · simp only [G,timeChange,hhi _ h1,hhi _ h2,sub_self,Complex.ofReal_zero,smul_zero]
    · simp only [G,timeChange,hlo _ h1,hlo _ h2,sub_self,Complex.ofReal_zero,smul_zero]
  refine ⟨f,?_⟩
  let L := (lorentzEquiv A).symm.toContinuousLinearMap
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (max M (‖L‖ * (M + ‖a‖))))] with R hR
  intro μ x hx
  have ht : ∀ᶠ z in 𝓝 x, z ∈ timeRegion a A M := (timeRegion_open a A M).mem_nhds (hK x hx)
  have he' : (f : Space → ℂ) =ᶠ[𝓝 x] G := ht.mono he
  filter_upwards [ht,he'.eventuallyEq_nhds] with y hy heq
  have hb' : ‖y‖ ≤ (R:ℝ)+1 ∨ 2 < y 3 ∨ y 3 < -2 := by
    rcases hy with hy|hy|hy
    · exact Or.inl (hy.le.trans ((le_max_left _ _).trans
        (hR.trans (le_add_of_nonneg_right zero_le_one))))
    · exact Or.inr (Or.inl hy.2)
    · exact Or.inr (Or.inr hy.2)
  have ha' : ‖L (y-a)‖ ≤ (R:ℝ)+1 ∨ 2 < L (y-a) 3 ∨ L (y-a) 3 < -2 := by
    rcases hy with hy|hy|hy
    · left
      calc
        _ ≤ ‖L‖ * ‖y-a‖ := L.le_opNorm _
        _ ≤ ‖L‖ * (M + ‖a‖) := mul_le_mul_of_nonneg_left
          ((norm_sub_le y a).trans (add_le_add_left hy.le _)) (norm_nonneg _)
        _ ≤ (R:ℝ)+1 := (le_max_right _ _).trans (hR.trans (le_add_of_nonneg_right zero_le_one))
    · exact Or.inr (Or.inl hy.1)
    · exact Or.inr (Or.inr hy.1)
  rw [heq.fderiv_eq,show poincareSmear a A (chargeSequence R) y = chargeSequence R (L (y-a))
    from rfl,chargeSequence_time_eq R _ ha',chargeSequence_time_eq R _ hb']
  exact timeChange_derivative a A hd y μ

theorem lorentz_charge_primitive (a : Space) (A : Spin) (M : ℝ) (K : Set Space)
    (hK : ∀ x ∈ K, ‖x‖ < M ∨ (2 < (lorentzEquiv A).symm (x-a) 3 ∧ 2 < x 3) ∨
      ((lorentzEquiv A).symm (x-a) 3 < -2 ∧ x 3 < -2)) :
    ∀ᶠ R in atTop, ∃ f : 𝓢(Space,ℂ), ∀ μ : Fin 4, ∀ x ∈ K, ∀ᶠ y in 𝓝 x,
      fderiv ℝ f y (EuclideanSpace.single μ 1) =
        (((lorentzEquiv A).symm (EuclideanSpace.single μ 1) 3 : ℝ) : ℂ) *
          poincareSmear a A (chargeSequence R) y -
        (if μ = 3 then chargeSequence R y else 0) := by
  obtain ⟨f,hf⟩ := lorentz_charge_primitive_fixed a A M K hK
  exact hf.mono (fun _ h => ⟨f,h⟩)

end
end Paper
