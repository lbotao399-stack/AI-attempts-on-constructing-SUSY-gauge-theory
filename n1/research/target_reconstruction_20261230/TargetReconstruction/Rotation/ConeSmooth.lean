import TargetReconstruction.Rotation.ConeBump

/-! # Local smoothing at separated configurations -/

namespace TargetReconstruction.Rotation.Cone
open Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

open Metric ContinuousLinearMap
open scoped Convolution
local instance piHaar (n : ℕ) : (volume : Measure (Fin n → Space)).IsAddHaarMeasure :=
  inferInstanceAs (Measure.pi (fun _ : Fin n => (volume : Measure Space))).IsAddHaarMeasure


variable {V : Type} [AddCommGroup V] [Module ℂ V] {k : ℕ}
  {o : Ops V} {G : Points V}

def density (r : ℝ) (y : Fin k → Space) := ∏ j, bump r (y j)

lemma density_bound {r : ℝ} {y : Fin k → Space} (h : density r y ≠ 0) : ‖y‖ ≤ |r| := by
  apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
  intro i
  exact le_of_not_gt fun e => Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ _) (bump_zero _ e.le)

private lemma density_one {r : ℝ} (hr : 0 < r) :
    ∫ y : Fin k → Space, density r y = 1 := by
  have e := integral_fintype_prod_eq_prod (E := fun _ : Fin k => Space)
    (fun _ => bump r) (μ := fun _ => volume)
  simp only [bump_one hr,Finset.prod_const_one] at e
  exact e

def average (r : ℝ) (F : (Fin k → Space) → ℂ) :=
  density r ⋆[lsmul ℝ ℝ, volume] F

lemma average_eq (r : ℝ) (F : (Fin k → Space) → ℂ) (x : Fin k → Space) :
    average r F x = ∫ y, (density r (y-x) : ℂ) * F y := by
  rw [average,convolution_eq_swap]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have e : density r (x-y) = density r (y-x) := by
    rw [← neg_sub y x]; simp only [density,Pi.neg_apply,bump_neg]
  dsimp only
  rw [e]
  exact Complex.real_smul

lemma local_average (F : (Fin k → Space) → ℂ) {x : Fin k → Space}
    (c : ∀ᶠ y in 𝓝 x, ContinuousAt F y) :
    Tendsto (fun r => average r F x) (𝓝[>] 0) (𝓝 (F x)) ∧
    ∀ᶠ r in 𝓝[>] (0:ℝ), ContDiffAt ℝ 2 (average r F) x := by
  obtain ⟨δ,p,b⟩ := Metric.nhds_basis_closedBall.mem_iff.mp c
  let U := closedBall x δ
  let H := U.indicator F
  have i : Integrable H := by
    have a : ContinuousOn F U := fun y hy => (show ContinuousAt F y from b hy).continuousWithinAt
    exact (integrable_indicator_iff measurableSet_closedBall).mpr (a.integrableOn_compact (isCompact_closedBall _ _))
  have near : H =ᶠ[𝓝 x] F := by
    filter_upwards [closedBall_mem_nhds x p] with y hy using Set.indicator_of_mem hy _
  have eq : ∀ᶠ r in 𝓝[>] (0:ℝ), average r H =ᶠ[𝓝 x] average r F := by
    have u := (continuous_abs.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    filter_upwards [u.eventually (gt_mem_nhds (show |(0:ℝ)| < δ/2 by simp [p]))] with r hr
    filter_upwards [Metric.ball_mem_nhds x (half_pos p)] with y hy
    simp only [average,convolution_def]
    apply integral_congr_ae
    refine .of_forall fun z => ?_
    by_cases h : density r z = 0
    · simp [h]
    · have e : y - z ∈ U := by
        change dist (y-z) x ≤ δ
        have d := density_bound h
        rw [mem_ball,dist_eq_norm] at hy
        rw [dist_eq_norm,show y-z-x = (y-x)-z by abel]
        exact (norm_sub_le _ _).trans (by linarith)
      dsimp only
      rw [show H (y-z) = F (y-z) from Set.indicator_of_mem e _]
  constructor
  · have z : Tendsto (fun r : ℝ => Function.support (density (k := k) r)) (𝓝[>] 0)
        (𝓝 0).smallSets := by
      rw [tendsto_smallSets_iff]
      intro s hs
      obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp hs
      filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds hε)] with r hr he
      intro y hy
      apply hb
      rw [mem_ball_zero_iff]
      exact (density_bound hy).trans_lt (by rw [abs_of_pos (show 0 < r from hr)]; exact he)
    have lim : Tendsto H (𝓝 x) (𝓝 (F x)) := c.self_of_nhds.tendsto.congr' near.symm
    refine Tendsto.congr' (eq.mono fun r er => er.eq_of_nhds) ?_
    exact convolution_tendsto_right (g := fun _ => H)
      (.of_forall fun _ _ => Finset.prod_nonneg fun _ _ => bump_nonneg _ _)
      (Eventually.mono self_mem_nhdsWithin fun _ hr => density_one hr) z
      (.of_forall fun _ => i.aestronglyMeasurable) (lim.comp tendsto_snd) tendsto_const_nhds
  · filter_upwards [eq] with r er
    have k' : HasCompactSupport (density (k := k) r) :=
      exists_compact_iff_hasCompactSupport.mp ⟨closedBall 0 |r|,isCompact_closedBall _ _,fun y hy =>
        Classical.byContradiction fun h => hy (mem_closedBall_zero_iff.mpr (density_bound h))⟩
    have sm : ContDiff ℝ 2 (density (k := k) r) :=
      contDiff_prod fun j _ => ((bump_diff r).of_le (by norm_cast : (2 : WithTop ℕ∞) ≤ ∞)).comp (by fun_prop : ContDiff ℝ 2 fun y : Fin k → Space => y j)
    exact (k'.contDiff_convolution_left (lsmul ℝ ℝ) sm i.locallyIntegrable).contDiffAt.congr_of_eventuallyEq er.symm

def eval (G : Points V) (r : ℝ) (w : Dots V) := value G (smear r w)

lemma eval_eq (G : Points V) (r : ℝ) (w : Dots V) :
    eval G r w = average r (fun y => G w.length y (fun j => (w.get j).1))
      (fun j => (w.get j).2) := by
  have aux (u : Word V) (n : ℕ) (e : n = u.length) :
      value G u = ∫ y : Fin n → Space, (∏ j, (u.get (j.cast e)).2 (y j)) *
        G n y (fun j => (u.get (j.cast e)).1) := by subst e; rfl
  rw [eval,aux _ w.length (by simp [smear]),average_eq]
  simp [density,smear]

lemma kernel_cont (h : RightAngles o G) {x : Fin k → Space} (hx : Function.Injective x)
    (v : Fin k → V) : ∀ᶠ y in 𝓝 x, ContinuousAt (fun y => G k y v) y := by
  have a : ∀ᶠ y in 𝓝 x, Function.Injective y := by
    unfold Function.Injective
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases e : i = j
    · exact .of_forall fun _ _ => e
    exact ((isOpen_ne_fun (continuous_apply i) (continuous_apply j)).eventually_mem
      (show x i ≠ x j from fun q => e (hx q))).mono fun _ l b => (l b).elim
  exact a.eventually_nhds.mono fun y hy => (h.smooth _ v).continuousOn.continuousAt hy

omit [AddCommGroup V] [Module ℂ V] in
lemma injective {r : ℝ} {w : Dots V} (h : Ordered r w) :
    Function.Injective fun j => (w.get j).2 := by
  intro i j e
  have b := congrArg (fun x : Space => x 3) e
  by_contra n
  rcases lt_or_gt_of_ne n with l|l
  · linarith [List.pairwise_iff_get.mp h i j l,abs_nonneg r]
  · linarith [List.pairwise_iff_get.mp h j i l,abs_nonneg r]

lemma eval_lim (h : RightAngles o G) {w : Dots V} (hw : Ordered 0 w) :
    Tendsto (fun r => eval G r w) (𝓝[>] 0) (𝓝 (dots G w)) := by
  simp_rw [eval_eq]
  exact (local_average _ (kernel_cont h (injective hw) _)).1

end
end TargetReconstruction.Rotation.Cone
