import ChargeLimit.Profiles
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.RealDeriv

/-! From a change of normalized clocks to a compactly supported
space-time potential and a current on a spacelike shell. -/
noncomputable section
open Paper Filter MeasureTheory Set LineDeriv
open scoped Topology ContDiff
namespace ChargeLimit.Physical

theorem time_bound {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ tsupport f, |t| ≤ M := by
  obtain ⟨B,h⟩ := (show IsCompact (tsupport f) from hf).exists_bound_of_continuousOn
    (f:=id) continuousOn_id
  refine ⟨max B 0,le_max_right _ _,fun t ht => ?_⟩
  simpa using (h t ht).trans (le_max_left B 0)

/-- This primitive vanishes at *both* ends because the clocks have
the same integral. -/
theorem compact_primitive {f : ℝ → ℝ} (hf : HasCompactSupport f)
    (df : ContDiff ℝ ∞ f) (hi : ∫ t, f t = 0) :
    ∃ p : ℝ → ℝ, HasCompactSupport p ∧ ContDiff ℝ ∞ p ∧ ∀ t, HasDerivAt p (f t) t := by
  obtain ⟨M,hM,h⟩ := time_bound hf
  let a := -M-1
  let p (s : ℝ) := ∫ x in a..s, f x
  have hd (s : ℝ) : HasDerivAt p (f s) s :=
    intervalIntegral.integral_hasDerivAt_right (df.continuous.intervalIntegrable a s)
      (df.continuous.stronglyMeasurableAtFilter _ _) df.continuous.continuousAt
  refine ⟨p,?_,contDiff_infty_iff_deriv.mpr ⟨fun s => (hd s).differentiableAt,?_⟩,hd⟩
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=a) (b:=M))
    intro s hs
    constructor
    · by_contra! hsa
      apply hs
      change (∫ x in a..s, f x) = 0
      rw [intervalIntegral.integral_symm,intervalIntegral.integral_of_le hsa.le]
      suffices hz : ∀ x ∈ Ioc s a, f x = 0 by
        rw [setIntegral_eq_zero_of_forall_eq_zero hz,neg_zero]
      intro x hx
      by_contra hn
      have he := (abs_le.mp (h x (subset_tsupport _ hn))).1
      dsimp [a] at hx
      linarith [hx.2]
    · by_contra! hMs
      apply hs
      change (∫ x in a..s, f x) = 0
      rw [intervalIntegral.integral_of_le (by dsimp [a]; linarith : a ≤ s),← hi]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      by_contra hn
      have he := abs_le.mp (h x (subset_tsupport _ hn))
      exact hx ⟨by dsimp [a]; linarith [he.1],he.2.trans hMs.le⟩
  · rw [show deriv p = f from funext fun s => (hd s).deriv]
    exact df

theorem normalized_primitive (h g : Profile) :
    ∃ p : ℝ → ℝ, HasCompactSupport p ∧ ContDiff ℝ ∞ p ∧
      ∀ t, HasDerivAt p (h.factors.t t - g.factors.t t) t := by
  have hc := h.factors.smoothTime.continuous
  have gc := g.factors.smoothTime.continuous
  apply compact_primitive (h.factors.timeCompact.sub g.factors.timeCompact)
    (h.factors.smoothTime.sub g.factors.smoothTime)
  simp only [Pi.sub_apply]
  rw [integral_sub (hc.integrable_of_hasCompactSupport h.factors.timeCompact)
    (gc.integrable_of_hasCompactSupport g.factors.timeCompact), h.factors.integral,
    g.factors.integral,sub_self]

def partialTest (F : Test) (μ : Fin 4) : Test := ∂_{EuclideanSpace.single μ (1:ℝ)} F

theorem partial_eq (F : Test) (μ : Fin 4) (x : X) :
    partialTest F μ x = fderiv ℝ F x (EuclideanSpace.single μ 1) := rfl

/-- On any fixed open cylinder, a sufficiently wide footprint is exactly
constant. The bound is uniform in its time coordinate. -/
lemma Factors.interior {h : Profile} (F : Factors h) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n x, ‖space x‖ < δ * length n → F.b (footprint n x) = 1 := by
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp F.flat
  refine ⟨δ,hδ,fun n x hx => hb ?_⟩
  rw [Metric.mem_ball,dist_zero_right,footprint,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (length_pos n)),← div_eq_inv_mul]
  exact (div_lt_iff₀ (length_pos n)).mpr hx

def Outside (L U : ℝ) (f : Test) : Prop :=
  ∀ x ∈ tsupport f, L ≤ ‖space x‖ ∧ |x 3| ≤ U

lemma Outside.mirror {f : Test} {L U : ℝ} (hf : Outside L U f) :
    Outside L U (ChargeLimit.mirror f) := by
  unfold Outside
  rwa [mirror_support]

def timeSlice (μ : Fin 4) (f : Test) : Test := if μ = 3 then f else 0

lemma derivative_on_plateau {p : ℝ → ℝ} {d : ℝ} {F : Test} {x : X}
    (hp : HasDerivAt p d (x 3))
    (he : ⇑F =ᶠ[𝓝 x] fun z => (p (z 3) : ℂ)) (μ : Fin 4) :
    partialTest F μ x = if μ = 3 then (d:ℂ) else 0 := by
  have hd : HasFDerivAt (fun z => (p (z 3) : ℂ)) (clock.smulRight (d:ℂ)) x :=
    hp.ofReal_comp.hasFDerivAt.comp x clock.hasFDerivAt
  rw [partial_eq,(hd.congr_of_eventuallyEq he).fderiv]
  simp [eq_comm]

lemma outside_of_bounds {f : Test} {L U : ℝ}
    (hl : ∀ x, ‖space x‖ < L → f x = 0) (hu : ∀ x, U < |x 3| → f x = 0) :
    Outside L U f := by
  have hk : IsClosed {x : X | L ≤ ‖space x‖ ∧ |x 3| ≤ U} :=
    (isClosed_le continuous_const space.continuous.norm).inter
      (isClosed_le clock.continuous.abs continuous_const)
  have hs : Function.support f ⊆ {x : X | L ≤ ‖space x‖ ∧ |x 3| ≤ U} :=
    fun x hx => ⟨le_of_not_gt fun h => hx (hl x h), le_of_not_gt fun h => hx (hu x h)⟩
  exact fun _ hx => closure_minimal hs hk hx

/-- The support decomposition is an identity of *test functions*. It is
independent of the quantum theory. The radius i of the potential need not
equal j, and both clocks can change. -/
theorem shell_decomposition (h g : Profile) :
    ∃ U δ : ℝ, 0 ≤ U ∧ 0 < δ ∧ ∀ i j : ℕ, ∃ F : Test, ∀ μ,
      Outside (δ * min (length i) (length j)) U
        (timeSlice μ (h i - g j) - partialTest F μ) := by
  obtain ⟨p,hp,dp,hd⟩ := normalized_primitive h g
  obtain ⟨A,hA,ha⟩ := time_bound h.factors.timeCompact
  obtain ⟨B,hB,hb⟩ := time_bound g.factors.timeCompact
  obtain ⟨C,hC,hc⟩ := time_bound hp
  obtain ⟨δ,dpos,hδ⟩ := h.factors.interior
  obtain ⟨ε,epos,hε⟩ := g.factors.interior
  let η := min δ ε
  have e : 0 < η := lt_min dpos epos
  refine ⟨A+B+C,η,by positivity,e,?_⟩
  intro i j
  let F := test p h.factors.b hp h.factors.spaceCompact dp h.factors.smoothSpace i
  have eqF (x : X) : F x = (↑(p (x 3) * h.factors.b (footprint i x)) : ℂ) := rfl
  refine ⟨F,fun μ => outside_of_bounds ?_ ?_⟩
  · intro x hx
    have hi : ‖space x‖ < δ * length i :=
      hx.trans_le (mul_le_mul (min_le_left _ _) (min_le_left _ _)
        (le_min (length_pos _).le (length_pos _).le) dpos.le)
    have hj : ‖space x‖ < ε * length j :=
      hx.trans_le (mul_le_mul (min_le_right _ _) (min_le_right _ _)
        (le_min (length_pos _).le (length_pos _).le) epos.le)
    have he : ⇑F =ᶠ[𝓝 x] fun z => (p (z 3) : ℂ) := by
      filter_upwards [space.continuous.norm.continuousAt.eventually
        (gt_mem_nhds hi)] with y hy
      simp [eqF,hδ _ _ hy]
    have hd' := derivative_on_plateau (hd (x 3)) he μ
    rw [sub_apply,hd']
    by_cases hm : μ = 3 <;> simp [timeSlice,hm,h.factors.eqn,g.factors.eqn,
      hδ _ _ hi,hε _ _ hj]
  · intro x hx
    have he : h.factors.t (x 3) = 0 := by
      by_contra hn
      linarith [ha _ (subset_tsupport _ hn)]
    have ge : g.factors.t (x 3) = 0 := by
      by_contra hn
      linarith [hb _ (subset_tsupport _ hn)]
    have ht : tsupport F ⊆ clock ⁻¹' tsupport p := by
      apply closure_minimal _ ((isClosed_tsupport _).preimage clock.continuous)
      intro z hz
      apply subset_tsupport
      intro hn
      exact hz (by simp [eqF,show p (z 3) = 0 from hn])
    have hz : partialTest F μ x = 0 := by
      by_contra hn
      have hm : x ∈ tsupport F :=
        SchwartzMap.tsupport_lineDerivOp_subset (EuclideanSpace.single μ 1) F
          (subset_tsupport (partialTest F μ) hn)
      have := hc _ (ht hm)
      change |x 3| ≤ C at this
      linarith
    rw [sub_apply,hz]
    by_cases hm : μ = 3 <;> simp [timeSlice,hm,h.factors.eqn,g.factors.eqn,he,ge]

end ChargeLimit.Physical
