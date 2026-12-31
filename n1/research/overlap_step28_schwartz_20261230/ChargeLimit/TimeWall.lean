import ChargeLimit.Orientation

/-! A change of spacelike slice. Compare a fixed clock with its
Poincaré transform using a compactly supported potential. Only its
local germ on the causal hull of the insertion will be prescribed. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology ContDiff
namespace ChargeLimit.Physical.Frames

def tilt (a : X) (A : Spin) (f : Test) : Test := CoreDomain.push (back a A) A⁻¹ f

lemma tilt_eval (a : X) (A : Spin) (f : Test) (x : X) : tilt a A f x = f (event a A x) := by
  have he : event (back a A) A⁻¹ (event a A x) = x := by
    change -L A⁻¹ a + L A⁻¹ (a + L A x) = x
    rw [map_add,inverse,neg_add_cancel_left]
  have ht : tilt a A f (event (back a A) A⁻¹ (event a A x)) = f (event a A x) :=
    CoreDomain.push_eval (back a A) A⁻¹ f (event a A x)
  rwa [he] at ht

lemma integral_clock (h : Profile) :
    ∃ (M : ℝ) (p : ℝ → ℝ), 0 ≤ M ∧ ContDiff ℝ ∞ p ∧
      (∀ s, HasDerivAt p (h.factors.t s) s) ∧
      (∀ s, M < |s| → h.factors.t s = 0) ∧
      ∀ s t, same_end M s t → p s = p t := by
  obtain ⟨M,hM,hc⟩ := time_bound h.factors.timeCompact
  let p (s : ℝ) := ∫ x in (0:ℝ)..s, h.factors.t x
  have hd := h.factors.smoothTime.continuous
  have hp (s : ℝ) : HasDerivAt p (h.factors.t s) s :=
    intervalIntegral.integral_hasDerivAt_right (hd.intervalIntegrable 0 s)
      (hd.stronglyMeasurableAtFilter _ _) hd.continuousAt
  have hz (s : ℝ) (hs : M < |s|) : h.factors.t s = 0 :=
    Classical.byContradiction fun he => hs.not_ge (hc _ (subset_tsupport _ he))
  refine ⟨M,p,hM,?_,hp,hz,?_⟩
  · rw [contDiff_infty_iff_deriv,show deriv p = h.factors.t from funext fun s => (hp s).deriv]
    exact ⟨fun s => (hp s).differentiableAt,h.factors.smoothTime⟩
  · intro s t hs
    have he : ∫ x in s..t, h.factors.t x = 0 := by
      apply intervalIntegral.integral_zero_ae
      refine Eventually.of_forall fun x hx => hz x ?_
      rw [mem_uIoc] at hx
      rcases hs with hs|hs <;> rcases hx with hx|hx <;>
        rw [lt_abs] <;> first | left; linarith | right; linarith
    have h₁ := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
      (hd.intervalIntegrable 0 s) (hd.intervalIntegrable s t)
    rw [he,add_zero] at h₁
    exact h₁

lemma smooth_event (a : X) (A : Spin) : ContDiff ℝ ∞ (event a A) :=
  contDiff_const.add (L A).contDiff

def freePotential (a : X) (A : Spin) (p : ℝ → ℝ) (x : X) :=
  (p (x 3) : ℂ) - (p (event a A x 3) : ℂ)

lemma potential_smooth (a : X) (A : Spin) {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ (freePotential a A p) :=
  (Complex.ofRealCLM.contDiff.comp (hp.comp clock.contDiff)).sub
    (Complex.ofRealCLM.contDiff.comp (hp.comp (clock.contDiff.comp (smooth_event a A))))

lemma potential_derivative {a : X} {A : Spin} {p : ℝ → ℝ} {d : ℝ → ℝ}
    (hp : ∀ s, HasDerivAt p (d s) s) {F : Test} {x : X}
    (he : ⇑F =ᶠ[𝓝 x] freePotential a A p) (μ : Fin 4) :
    partialTest F μ x = (if μ = 3 then (d (x 3):ℂ) else 0) -
      (lorentz A 3 μ : ℂ) * d (event a A x 3) := by
  have hx : HasFDerivAt (event a A) (L A).toContinuousLinearMap x :=
    (hasFDerivAt_const_add_iff a).mpr (L A).hasFDerivAt
  have ht : HasFDerivAt (fun z : X => (p (z 3):ℂ))
      (clock.smulRight (d (x 3):ℂ)) x :=
    (hp _).ofReal_comp.hasFDerivAt.comp x clock.hasFDerivAt
  have ht' : HasFDerivAt (fun z : X => (p (event a A z 3):ℂ))
      ((clock.smulRight (d (event a A x 3):ℂ)).comp (L A).toContinuousLinearMap) x :=
    ((hp _).ofReal_comp.hasFDerivAt.comp (event a A x) clock.hasFDerivAt).comp x hx
  rw [partial_eq,((ht.sub ht').congr_of_eventuallyEq he).fderiv]
  simp [L_col,eq_comm,Complex.real_smul]

def region (a : X) (A : Spin) (R M : ℝ) (x : X) : Prop :=
  ‖x‖ < R ∨ same_end M (x 3) (event a A x 3)

lemma region_open (a : X) (A : Spin) (R M : ℝ) :
    IsOpen {x | region a A R M x} := by
  have hc := clock.continuous
  have he := hc.comp (smooth_event a A).continuous
  exact (isOpen_lt continuous_norm continuous_const).union
    (((isOpen_lt continuous_const hc).inter (isOpen_lt continuous_const he)).union
      ((isOpen_lt hc continuous_const).inter (isOpen_lt he continuous_const)))

lemma compact_potential (a : X) (A : Spin) (R M : ℝ) {p : ℝ → ℝ}
    (hp : ContDiff ℝ ∞ p) (hs : ∀ s t, same_end M s t → p s = p t) :
    ∃ F : Test, ∀ x, region a A R M x → ⇑F =ᶠ[𝓝 x] freePotential a A p := by
  obtain ⟨n,hn⟩ := (radius_top.eventually (eventually_ge_atTop R)).exists
  let F : Test := (((bump n).hasCompactSupport.comp_left (g:=fun t : ℝ => (t:ℂ))
    (by simp)).mul_right (f':=freePotential a A p)).toSchwartzMap
      ((Complex.ofRealCLM.contDiff.comp (bump n).contDiff).mul (potential_smooth a A hp))
  refine ⟨F,fun x hx => ?_⟩
  filter_upwards [(region_open a A R M).mem_nhds hx] with y hy
  change (bump n y : ℂ) * freePotential a A p y = _
  rcases hy with hy|hy
  · have hb : bump n y = 1 := (bump n).one_of_mem_closedBall
      (by simpa [Metric.mem_closedBall,dist_zero_right,bump] using hy.le.trans hn)
    rw [hb,Complex.ofReal_one,one_mul]
  · simp [freePotential,hs _ _ hy]

lemma flat_test (h : Profile) (R : ℝ) :
    ∀ᶠ n in atTop, ∀ x : X, ‖x‖ ≤ R → h n x = (h.factors.t (x 3):ℂ) := by
  obtain ⟨δ,hδ,hb⟩ := h.factors.interior
  filter_upwards [length_top.eventually (eventually_gt_atTop (R/δ))] with n hn
  intro x hx
  have he : ‖space x‖ < δ * length n :=
    ((space_le _).trans hx).trans_lt ((div_lt_iff₀' hδ).mp hn)
  rw [h.factors.eqn,hb _ _ he,mul_one]

def tiltDiff (a : X) (A : Spin) (f : Test) (μ : Fin 4) :=
  timeSlice μ f - (lorentz A 3 μ : ℂ) • tilt a A f

/-- One compact potential works for *all* sufficiently wide profiles
with the given clock and shape. No derivative estimate on the remote
part of a boosted spatial cutoff is needed. -/
theorem change_of_slice (h : Profile) (a : X) (A : Spin) (r : ℝ) (hr : 0 ≤ r) :
    ∃ F : Test, ∀ᶠ n in atTop, ∀ (μ : Fin 4) (x : X),
      x ∈ tsupport (tiltDiff a A (h n) μ - partialTest F μ) →
        ∀ y : X, ‖y‖ ≤ r → lorentzForm (x-y) (x-y) < 0 := by
  obtain ⟨M,p,hM,dp,hp,hz,hs⟩ := integral_clock h
  obtain ⟨R,_,hR⟩ := same_end_of_far a A r M hr hM
  obtain ⟨F,hF⟩ := compact_potential a A R M dp hs
  refine ⟨F,?_⟩
  filter_upwards [flat_test h R,flat_test h (‖a‖ + ‖(L A).toContinuousLinearMap‖ * R)]
    with n hn hn'
  intro μ x hx y hy
  by_contra! hc
  have hu : region a A R M x := or_iff_not_imp_left.mpr fun hh =>
    hR x y hy (le_of_not_gt hh) hc
  refine (show x ∉ tsupport (tiltDiff a A (h n) μ - partialTest F μ) from ?_) hx
  rw [notMem_tsupport_iff_eventuallyEq]
  filter_upwards [(region_open a A R M).mem_nhds hu] with z hz'
  have hd := potential_derivative hp (hF z hz') μ
  have he : h n z = (h.factors.t (z 3):ℂ) ∧
      h n (event a A z) = (h.factors.t (event a A z 3):ℂ) := by
    rcases hz' with hu|hu
    · exact ⟨hn z hu.le,hn' _ (event_bound hu.le _ _)⟩
    have ha := hz (z 3) (by rcases hu with hh|hh <;> rw [lt_abs] <;> grind)
    have hb := hz (event a A z 3) (by rcases hu with hh|hh <;> rw [lt_abs] <;> grind)
    simp [h.factors.eqn,ha,hb]
  change (tiltDiff a A (h n) μ - partialTest F μ) z = 0
  rw [sub_apply,hd]
  by_cases hm : μ = 3 <;> simp [tiltDiff,timeSlice,hm,tilt_eval,he.1,he.2]

end ChargeLimit.Physical.Frames
