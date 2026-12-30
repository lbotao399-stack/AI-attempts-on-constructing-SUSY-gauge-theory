import Mathlib

/-! # The flux of a conserved Euclidean current through two time slices

`γ` is a current on `ℝ × ℝ³` without the origin, with divergence zero. Its flux around the origin, computed with a cutoff function, is the
limit of the difference of its charges on the slices `-ε` and `ε`. -/

noncomputable section

open scoped Topology ContDiff
open MeasureTheory Filter Set Function

namespace RealFlux

/-- Space. -/
abbrev X3 := Fin 3 → ℝ
/-- Euclidean time and space. -/
abbrev Pt := ℝ × X3

/-- The unit vector in the direction `k` of space. -/
def ek (k : Fin 3) : Pt := (0, Pi.single k 1)
/-- The unit vector of time. -/
def et : Pt := (1, 0)

/-- `Σ γ_ν ∂_ν h`. The index `0` is time. -/
def flux (γ : Fin 4 → Pt → ℂ) (h : Pt → ℂ) (p : Pt) : ℂ :=
  γ 0 p * fderiv ℝ h p et + ∑ k : Fin 3, γ k.succ p * fderiv ℝ h p (ek k)

/-- A current without divergence away from the origin. -/
structure Current (γ : Fin 4 → Pt → ℂ) : Prop where
  smooth : ∀ ν, ContDiffOn ℝ ∞ (γ ν) {p | p ≠ 0}
  div : ∀ p, p ≠ 0 → fderiv ℝ (γ 0) p et + ∑ k : Fin 3, fderiv ℝ (γ k.succ) p (ek k) = 0

variable {γ : Fin 4 → Pt → ℂ}

theorem Current.at (hγ : Current γ) (ν : Fin 4) {p : Pt} (hp : p ≠ 0) : ContDiffAt ℝ ∞ (γ ν) p :=
  (hγ.smooth ν).contDiffAt (isOpen_ne.mem_nhds hp)

theorem Current.diff (hγ : Current γ) (ν : Fin 4) {p : Pt} (hp : p ≠ 0) : DifferentiableAt ℝ (γ ν) p :=
  (hγ.at ν hp).differentiableAt (by simp)

theorem ne_of_time {p : Pt} (h : p.1 ≠ 0) : p ≠ 0 := fun e => h (by simp [e])

/-- The derivative of a function on a slice. -/
theorem slice_fderiv {F : Pt → ℂ} {s : ℝ} {x : X3} (h : DifferentiableAt ℝ F (s, x)) (k : Fin 3) :
    fderiv ℝ (fun x => F (s, x)) x (Pi.single k 1) = fderiv ℝ F (s, x) (ek k) := by
  have := (h.hasFDerivAt.comp x (hasFDerivAt_prodMk_right s x)).fderiv
  rw [show (F ∘ fun x => (s, x)) = fun x => F (s, x) from rfl] at this
  rw [this]; simp [ek]

/-- Outside a closed set where `F` vanishes the derivative vanishes. -/
theorem fderiv_off {F : Pt → ℂ} {S : Set X3} (hS : IsClosed S) (h0 : ∀ p : Pt, p.2 ∉ S → F p = 0) {p : Pt} (hp : p.2 ∉ S) :
    fderiv ℝ F p = 0 := by
  have : F =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [(hS.isOpen_compl.preimage continuous_snd).mem_nhds hp] with q hq using h0 q hq
  rw [this.fderiv_eq]; simp

theorem integral_on {F : X3 → ℂ} {S : Set X3} (h0 : ∀ x, x ∉ S → F x = 0) : ∫ x in S, F x = ∫ x, F x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => h0 x hx

/-- The derivative of an integral over a slice. -/
theorem slice_param {F : Pt → ℂ} {S : Set X3} (hS : IsCompact S) (h0 : ∀ p : Pt, p.2 ∉ S → F p = 0)
    (hF : ContDiffOn ℝ 1 F {p | p.1 ≠ 0}) {s₀ : ℝ} (hs : s₀ ≠ 0) :
    HasDerivAt (fun s => ∫ x, F (s, x)) (∫ x, fderiv ℝ F (s₀, x) et) s₀ := by
  have op : IsOpen {p : Pt | p.1 ≠ 0} := isOpen_ne_fun continuous_fst continuous_const
  have d1 : ContinuousOn (fun p : Pt => fderiv ℝ F p et) {p | p.1 ≠ 0} :=
    (hF.continuousOn_fderiv_of_isOpen op le_rfl).clm_apply continuousOn_const
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 (isOpen_ne (x := (0 : ℝ))) s₀ hs
  have sub : Metric.closedBall s₀ (r / 2) ⊆ {s | s ≠ 0} := (Metric.closedBall_subset_ball (by linarith)).trans hr
  obtain ⟨C, hC⟩ := ((isCompact_closedBall s₀ (r / 2)).prod hS).exists_bound_of_continuousOn
    (d1.mono fun p hp => sub hp.1)
  have cF : ∀ s ≠ 0, Continuous fun x => F (s, x) := fun s h =>
    continuous_iff_continuousAt.2 fun x => ((hF.continuousOn.continuousAt (op.mem_nhds h)).comp (f := fun x => (s, x)) (by fun_prop))
  have cd : Continuous fun x => fderiv ℝ F (s₀, x) et :=
    continuous_iff_continuousAt.2 fun x => ((d1.continuousAt (op.mem_nhds hs)).comp (f := fun x => (s₀, x)) (by fun_prop))
  have fin : IsFiniteMeasure ((volume : Measure X3).restrict S) := ⟨by simpa using hS.measure_lt_top⟩
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure X3).restrict S) (F := fun s x => F (s, x))
    (F' := fun s x => fderiv ℝ F (s, x) et) (bound := fun _ => C) (ε := r / 2) (x₀ := s₀) (by linarith)
    (by filter_upwards [isOpen_ne.mem_nhds hs] with s h using (cF s h).aestronglyMeasurable)
    ((cF s₀ hs).continuousOn.integrableOn_compact hS) cd.aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem hS.measurableSet] with x hx s h
      exact hC (s, x) ⟨Metric.ball_subset_closedBall h, hx⟩)
    (integrable_const _)
    (Eventually.of_forall fun x s h => by
      have h' : s ≠ 0 := sub (Metric.ball_subset_closedBall h)
      have d := ((hF.contDiffAt (op.mem_nhds h')).differentiableAt le_rfl).hasFDerivAt (x := (s, x))
      exact d.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s x)))).2
  rw [integral_on fun x hx => by rw [fderiv_off hS.isClosed h0 hx]; rfl] at key
  exact key.congr_of_eventuallyEq (Eventually.of_forall fun s => (integral_on fun x hx => h0 (s, x) hx).symm)

/-- The charge on a slice changes by the flux. -/
theorem slice_deriv (hγ : Current γ) {h : Pt → ℂ} (hh : ContDiff ℝ ∞ h) {S : Set X3} (hS : IsCompact S)
    (h0 : ∀ p : Pt, p.2 ∉ S → h p = 0) {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun s => ∫ x, γ 0 (s, x) * h (s, x)) (∫ x, flux γ h (s, x)) s := by
  have dh : ∀ p, DifferentiableAt ℝ h p := fun p => (hh.differentiable (by simp)) p
  have F1 : ContDiffOn ℝ 1 (fun p => γ 0 p * h p) {p | p.1 ≠ 0} :=
    ((hγ.smooth 0).mono fun p hp => ne_of_time hp).mul hh.contDiffOn |>.of_le (by simp)
  have k1 := slice_param hS (F := fun p => γ 0 p * h p) (fun p hp => by simp [h0 p hp]) F1 hs
  convert k1 using 1
  have ns : ∀ x : X3, ((s, x) : Pt) ≠ 0 := fun x => ne_of_time hs
  have csl : HasCompactSupport fun x => h (s, x) :=
    HasCompactSupport.intro hS fun x hx => h0 (s, x) hx
  have sl : ContDiff ℝ ∞ fun x => h (s, x) := hh.comp (contDiff_prodMk_right s)
  have gsl : ∀ ν, ContDiff ℝ ∞ fun x => γ ν (s, x) := fun ν =>
    contDiff_iff_contDiffAt.2 fun x => (hγ.at ν (ns x)).comp x (contDiff_prodMk_right s).contDiffAt
  have dsl : ∀ {a : X3 → ℂ}, ContDiff ℝ ∞ a → ∀ v, Continuous fun x => fderiv ℝ a x v := fun ha v =>
    (ha.continuous_fderiv (by simp)).clm_apply continuous_const
  have parts : ∀ k : Fin 3, ∫ x, γ k.succ (s, x) * fderiv ℝ h (s, x) (ek k) = -∫ x, fderiv ℝ (γ k.succ) (s, x) (ek k) * h (s, x) := fun k => by
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure X3)) (𝕜 := ℂ) (f := fun x => γ k.succ (s, x))
      (g := fun x => h (s, x)) (v := Pi.single k 1)
      (((dsl (gsl _) _).mul sl.continuous).integrable_of_hasCompactSupport csl.mul_left)
      (((gsl _).continuous.mul (dsl sl _)).integrable_of_hasCompactSupport ((csl.fderiv_apply ℝ _).mul_left))
      (((gsl _).continuous.mul sl.continuous).integrable_of_hasCompactSupport csl.mul_left)
      ((gsl _).differentiable (by simp)) (sl.differentiable (by simp))
    simpa only [slice_fderiv (dh _) k, slice_fderiv (hγ.diff k.succ (ns _)) k] using this
  have c0 : Continuous fun x => fderiv ℝ h (s, x) et :=
    ((hh.continuous_fderiv (by simp)).clm_apply continuous_const).comp (by fun_prop : Continuous fun x : X3 => ((s, x) : Pt))
  have ck : ∀ k, Continuous fun x => fderiv ℝ h (s, x) (ek k) := fun k =>
    ((hh.continuous_fderiv (by simp)).clm_apply continuous_const).comp (by fun_prop : Continuous fun x : X3 => ((s, x) : Pt))
  have gk : ∀ ν v, Continuous fun x => fderiv ℝ (γ ν) (s, x) v := fun ν v =>
    continuous_iff_continuousAt.2 fun x =>
      (((ContinuousLinearMap.apply ℝ ℂ v).continuous.continuousAt.comp
        ((hγ.at ν (ns x)).fderiv_right (m := 0) (by simp)).continuousAt).comp (f := fun x => (s, x)) (by fun_prop))
  have off : ∀ x, x ∉ S → fderiv ℝ h (s, x) = 0 := fun x hx => fderiv_off hS.isClosed h0 (p := (s, x)) hx
  have int : ∀ {a b : X3 → ℂ}, Continuous a → Continuous b → (∀ x, x ∉ S → b x = 0) → Integrable fun x => a x * b x := fun ha hb hz =>
    (ha.mul hb).integrable_of_hasCompactSupport (HasCompactSupport.intro hS fun x hx => by simp [hz x hx])
  have i0 := int (gsl 0).continuous c0 fun x hx => by simp [off x hx]
  have i1 : ∀ k : Fin 3, Integrable fun x => γ k.succ (s, x) * fderiv ℝ h (s, x) (ek k) := fun k =>
    int (gsl _).continuous (ck k) fun x hx => by simp [off x hx]
  have i2 : ∀ k : Fin 3, Integrable fun x => fderiv ℝ (γ k.succ) (s, x) (ek k) * h (s, x) := fun k =>
    int (gk _ _) sl.continuous fun x hx => h0 (s, x) hx
  have L : ∫ x, flux γ h (s, x) = (∫ x, γ 0 (s, x) * fderiv ℝ h (s, x) et) - ∑ k : Fin 3, ∫ x, fderiv ℝ (γ k.succ) (s, x) (ek k) * h (s, x) := by
    unfold flux
    rw [integral_add i0 (integrable_finset_sum _ fun k _ => i1 k), integral_finset_sum _ fun k _ => i1 k, Finset.sum_congr rfl fun k _ => parts k,
      Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [L, ← integral_finset_sum _ fun k _ => i2 k, ← integral_sub i0 (integrable_finset_sum _ fun k _ => i2 k)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have e := hγ.div (s, x) (ns x)
  have e2 : fderiv ℝ (fun p => γ 0 p * h p) (s, x) et = γ 0 (s, x) * fderiv ℝ h (s, x) et + h (s, x) * fderiv ℝ (γ 0) (s, x) et := by
    rw [fderiv_mul' (hγ.diff 0 (ns x)) (dh _)]; simp [mul_comm]
  simp only [e2, ← Finset.sum_mul]
  linear_combination (-h (s, x)) * e

theorem times_zero (hγ : Current γ) (ν : Fin 4) {ψ : Pt → ℂ} (hψ : Continuous ψ) (h0 : ∀ᶠ p in 𝓝 0, ψ p = 0) :
    Continuous fun p => γ ν p * ψ p := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : p = 0
  · have : (fun p => γ ν p * ψ p) =ᶠ[𝓝 p] fun _ => 0 := by
      rw [hp]; filter_upwards [h0] with q hq using by simp [hq]
    exact continuousAt_const.congr this.symm
  · exact (hγ.at ν hp).continuousAt.mul hψ.continuousAt

theorem flux_continuous (hγ : Current γ) {h : Pt → ℂ} (hh : ContDiff ℝ ∞ h) (h1 : ∀ᶠ p in 𝓝 0, h p = 1) : Continuous (flux γ h) := by
  have d0 : ∀ v, ∀ᶠ p in 𝓝 (0 : Pt), fderiv ℝ h p v = 0 := fun v => by
    filter_upwards [h1.eventually_nhds] with p hp
    have : h =ᶠ[𝓝 p] fun _ => 1 := hp
    rw [this.fderiv_eq]; simp
  have c : ∀ v, Continuous fun p => fderiv ℝ h p v := fun v => (hh.continuous_fderiv (by simp)).clm_apply continuous_const
  exact (times_zero hγ 0 (c et) (d0 et)).add (continuous_finset_sum _ fun k _ => times_zero hγ k.succ (c (ek k)) (d0 (ek k)))

theorem flux_support {h : Pt → ℂ} (hc : HasCompactSupport h) : HasCompactSupport (flux γ h) :=
  HasCompactSupport.intro hc fun p hp => by
    have : fderiv ℝ h p = 0 := image_eq_zero_of_nmem_tsupport fun q => hp (tsupport_fderiv_subset ℝ q)
    simp [flux, this]

/-- The flux of a plateau is the difference of the charges just before and just after time zero. -/
theorem flux_slices (hγ : Current γ) {h : Pt → ℂ} (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) (h1 : ∀ᶠ p in 𝓝 0, h p = 1)
    {χ : X3 → ℂ} (cχ : Continuous χ) (sχ : HasCompactSupport χ) (χ1 : ∀ᶠ x in 𝓝 0, χ x = 1) :
    Tendsto (fun ε : ℝ => ∫ x, χ x * (γ 0 (ε, x) - γ 0 (-ε, x))) (𝓝[>] 0) (𝓝 (-∫ p, flux γ h p)) := by
  let S : Set X3 := Prod.snd '' tsupport h ∪ tsupport χ
  have hS : IsCompact S := (hc.isCompact.image continuous_snd).union sχ
  have hS0 : ∀ p : Pt, p.2 ∉ S → h p = 0 := fun p hp => image_eq_zero_of_nmem_tsupport fun q => hp (Or.inl ⟨p, q, rfl⟩)
  have χ0 : ∀ x, x ∉ S → χ x = 0 := fun x hx => image_eq_zero_of_nmem_tsupport fun q => hx (Or.inr q)
  have I : Integrable (flux γ h) := (flux_continuous hγ hh h1).integrable_of_hasCompactSupport (flux_support hc)
  set m : ℝ → ℂ := fun s => ∫ x, flux γ h (s, x) with hm
  set n : ℝ → ℂ := fun s => ∫ x, γ 0 (s, x) * h (s, x) with hn
  have Im : Integrable m := I.integral_prod_left
  have E : ∫ p, flux γ h p = ∫ s, m s := integral_prod _ I
  have dn : ∀ s ≠ 0, HasDerivAt n (m s) s := fun s hs => slice_deriv hγ hh hS hS0 hs
  obtain ⟨B, hB⟩ := hc.isCompact.isBounded.exists_norm_le
  have far : ∀ s, B < |s| → n s = 0 := fun s hs => by
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
    have : h (s, x) = 0 := image_eq_zero_of_nmem_tsupport fun q => by
      have := (norm_fst_le ((s, x) : Pt)).trans (hB _ q)
      exact absurd this (not_le.2 hs)
    simp [this]
  have top : Tendsto n atTop (𝓝 0) := tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_gt_atTop B] with s hs using (far s (hs.trans_le (le_abs_self s))).symm
  have bot : Tendsto n atBot (𝓝 0) := tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_lt_atBot (-B)] with s hs using (far s (by linarith [neg_le_abs s])).symm
  let Z : ℝ → ℂ := fun s => ∫ x in S, γ 0 (s, x) * (χ x - h (s, x))
  have cZ : Continuous Z := by
    refine continuous_parametric_integral_of_continuous (f := fun s x => γ 0 (s, x) * (χ x - h (s, x))) ?_ hS
    refine times_zero hγ 0 (ψ := fun p => χ p.2 - h p) ((cχ.comp continuous_snd).sub hh.continuous) ?_
    filter_upwards [h1, continuous_snd.tendsto (0 : Pt) |>.eventually χ1] with p a b
    rw [a, b, sub_self]
  have eZ : ∀ s, Z s = ∫ x, γ 0 (s, x) * (χ x - h (s, x)) := fun s =>
    integral_on fun x hx => by simp [hS0 (s, x) hx, χ0 x hx]
  have step : ∀ ε > 0, ∫ x, χ x * (γ 0 (ε, x) - γ 0 (-ε, x)) = -(∫ s, m s) + (∫ s in (-ε)..ε, m s) + (Z ε - Z (-ε)) := fun ε e0 => by
    have a1 : ∫ s in Ioi ε, m s = 0 - n ε :=
      integral_Ioi_of_hasDerivAt_of_tendsto' (fun s hs => dn s (e0.trans_le hs).ne') Im.integrableOn top
    have a2 : ∫ s in Iic (-ε), m s = n (-ε) - 0 :=
      integral_Iic_of_hasDerivAt_of_tendsto' (fun s hs => dn s (by have := mem_Iic.1 hs; linarith)) Im.integrableOn bot
    have a3 : (∫ s in Iic ε, m s) + ∫ s in Ioi ε, m s = ∫ s, m s := intervalIntegral.integral_Iic_add_Ioi Im.integrableOn Im.integrableOn
    have a4 : (∫ s in Iic ε, m s) - ∫ s in Iic (-ε), m s = ∫ s in (-ε)..ε, m s :=
      intervalIntegral.integral_Iic_sub_Iic Im.integrableOn Im.integrableOn
    have cont : ∀ s ≠ 0, Continuous fun x : X3 => γ 0 (s, x) := fun s hs =>
      continuous_iff_continuousAt.2 fun x => ((hγ.at 0 (ne_of_time (p := (s, x)) hs)).continuousAt.comp (f := fun x => (s, x)) (by fun_prop))
    have ch : ∀ s, Continuous fun x : X3 => h (s, x) := fun s => hh.continuous.comp (by fun_prop)
    have i1 : ∀ s ≠ 0, Integrable fun x => γ 0 (s, x) * χ x := fun s hs =>
      ((cont s hs).mul cχ).integrable_of_hasCompactSupport sχ.mul_left
    have i2 : ∀ s ≠ 0, Integrable fun x => γ 0 (s, x) * h (s, x) := fun s hs =>
      ((cont s hs).mul (ch s)).integrable_of_hasCompactSupport (HasCompactSupport.intro hS fun x hx => by simp [hS0 (s, x) hx])
    have z : ∀ s ≠ 0, Z s = (∫ x, γ 0 (s, x) * χ x) - n s := fun s hs => by
      rw [eZ, hn, ← integral_sub (i1 s hs) (i2 s hs)]; exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    have l : ∫ x, χ x * (γ 0 (ε, x) - γ 0 (-ε, x)) = (∫ x, γ 0 (ε, x) * χ x) - ∫ x, γ 0 (-ε, x) * χ x := by
      rw [← integral_sub (i1 _ e0.ne') (i1 _ (by linarith))]; exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [l, z ε e0.ne', z (-ε) (by linarith)]
    linear_combination a4 + a1 + a2 - a3
  have lim1 : Tendsto (fun ε : ℝ => ∫ s in (-ε)..ε, m s) (𝓝 0) (𝓝 0) := by
    have c := intervalIntegral.continuous_primitive (fun a b => Im.intervalIntegrable (a := a) (b := b)) 0
    have t : Tendsto (fun ε : ℝ => (∫ s in (0 : ℝ)..ε, m s) - ∫ s in (0 : ℝ)..(-ε), m s) (𝓝 0) (𝓝 0) := by
      have := (c.tendsto 0).sub ((c.comp continuous_neg).tendsto 0)
      simpa using this
    refine t.congr fun ε => ?_
    rw [intervalIntegral.integral_interval_sub_left Im.intervalIntegrable Im.intervalIntegrable]
  have lim2 : Tendsto (fun ε : ℝ => Z ε - Z (-ε)) (𝓝 0) (𝓝 0) := by
    have := (cZ.tendsto 0).sub ((cZ.comp continuous_neg).tendsto 0)
    simpa using this
  have all := ((tendsto_const_nhds (x := -∫ s, m s)).add lim1).add lim2
  rw [add_zero, add_zero] at all
  rw [E]
  refine (all.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε e0 using (step ε e0).symm

end RealFlux
