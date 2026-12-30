import RealFlux.Slices

/-! # The flux of a conserved Euclidean current around one point of a strip

As in `RealFlux.Slices`, but the current `γ` is given only at the times `|s| < K`, away from one point `y`. The flux around `y` is the limit of the difference
of the charges just before and just after the time of `y`. -/

noncomputable section

open scoped Topology ContDiff
open MeasureTheory Filter Set Function

namespace WardReal
open RealFlux hiding slice_param slice_deriv

variable {γ : Fin 4 → Pt → ℂ}

/-- A current without divergence at the times in `A`. -/
structure CurrentAt (A : Set ℝ) (γ : Fin 4 → Pt → ℂ) : Prop where
  smooth : ∀ ν, ContDiffOn ℝ ∞ (γ ν) {p | p.1 ∈ A}
  div : ∀ p : Pt, p.1 ∈ A → fderiv ℝ (γ 0) p et + ∑ k : Fin 3, fderiv ℝ (γ k.succ) p (ek k) = 0

theorem CurrentAt.at {A : Set ℝ} (oA : IsOpen A) (hγ : CurrentAt A γ) (ν : Fin 4) {s : ℝ} (hs : s ∈ A) {x : X3} : ContDiffAt ℝ ∞ (γ ν) (s, x) :=
  (hγ.smooth ν).contDiffAt ((oA.preimage continuous_fst).mem_nhds hs)

theorem CurrentAt.diff {A : Set ℝ} (oA : IsOpen A) (hγ : CurrentAt A γ) (ν : Fin 4) {s : ℝ} (hs : s ∈ A) {x : X3} : DifferentiableAt ℝ (γ ν) (s, x) :=
  (hγ.at oA ν hs).differentiableAt (by simp)

/-- The derivative of an integral over a slice. -/
theorem slice_param {F : Pt → ℂ} {S : Set X3} (hS : IsCompact S) (h0 : ∀ p : Pt, p.2 ∉ S → F p = 0)
    {A : Set ℝ} (oA : IsOpen A) (hF : ContDiffOn ℝ 1 F {p | p.1 ∈ A}) {s₀ : ℝ} (hs : s₀ ∈ A) :
    HasDerivAt (fun s => ∫ x, F (s, x)) (∫ x, fderiv ℝ F (s₀, x) et) s₀ := by
  have op : IsOpen {p : Pt | p.1 ∈ A} := oA.preimage continuous_fst
  have d1 : ContinuousOn (fun p : Pt => fderiv ℝ F p et) {p | p.1 ∈ A} :=
    (hF.continuousOn_fderiv_of_isOpen op le_rfl).clm_apply continuousOn_const
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 oA s₀ hs
  have sub : Metric.closedBall s₀ (r / 2) ⊆ A := (Metric.closedBall_subset_ball (by linarith)).trans hr
  obtain ⟨C, hC⟩ := ((isCompact_closedBall s₀ (r / 2)).prod hS).exists_bound_of_continuousOn
    (d1.mono fun p hp => sub hp.1)
  have cF : ∀ s ∈ A, Continuous fun x => F (s, x) := fun s h =>
    continuous_iff_continuousAt.2 fun x => ((hF.continuousOn.continuousAt (op.mem_nhds h)).comp (f := fun x => (s, x)) (by fun_prop))
  have cd : Continuous fun x => fderiv ℝ F (s₀, x) et :=
    continuous_iff_continuousAt.2 fun x => ((d1.continuousAt (op.mem_nhds hs)).comp (f := fun x => (s₀, x)) (by fun_prop))
  have fin : IsFiniteMeasure ((volume : Measure X3).restrict S) := ⟨by simpa using hS.measure_lt_top⟩
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure X3).restrict S) (F := fun s x => F (s, x))
    (F' := fun s x => fderiv ℝ F (s, x) et) (bound := fun _ => C) (ε := r / 2) (x₀ := s₀) (by linarith)
    (by filter_upwards [oA.mem_nhds hs] with s h using (cF s h).aestronglyMeasurable)
    ((cF s₀ hs).continuousOn.integrableOn_compact hS) cd.aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem hS.measurableSet] with x hx s h
      exact hC (s, x) ⟨Metric.ball_subset_closedBall h, hx⟩)
    (integrable_const _)
    (Eventually.of_forall fun x s h => by
      have h' : s ∈ A := sub (Metric.ball_subset_closedBall h)
      have d := ((hF.contDiffAt (op.mem_nhds h')).differentiableAt le_rfl).hasFDerivAt (x := (s, x))
      exact d.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s x)))).2
  rw [integral_on fun x hx => by rw [fderiv_off hS.isClosed h0 hx]; rfl] at key
  exact key.congr_of_eventuallyEq (Eventually.of_forall fun s => (integral_on fun x hx => h0 (s, x) hx).symm)

/-- The charge on a slice changes by the flux. -/
theorem slice_deriv {A : Set ℝ} (oA : IsOpen A) (hγ : CurrentAt A γ) {h : Pt → ℂ} (hh : ContDiff ℝ ∞ h) {S : Set X3} (hS : IsCompact S)
    (h0 : ∀ p : Pt, p.2 ∉ S → h p = 0) {s : ℝ} (hs : s ∈ A) :
    HasDerivAt (fun s => ∫ x, γ 0 (s, x) * h (s, x)) (∫ x, flux γ h (s, x)) s := by
  have dh : ∀ p, DifferentiableAt ℝ h p := fun p => (hh.differentiable (by simp)) p
  have F1 : ContDiffOn ℝ 1 (fun p => γ 0 p * h p) {p | p.1 ∈ A} :=
    (hγ.smooth 0).mul hh.contDiffOn |>.of_le (by simp)
  have k1 := slice_param hS (F := fun p => γ 0 p * h p) (fun p hp => by simp [h0 p hp]) oA F1 hs
  convert k1 using 1
  have csl : HasCompactSupport fun x => h (s, x) :=
    HasCompactSupport.intro hS fun x hx => h0 (s, x) hx
  have sl : ContDiff ℝ ∞ fun x => h (s, x) := hh.comp (contDiff_prodMk_right s)
  have gsl : ∀ ν, ContDiff ℝ ∞ fun x => γ ν (s, x) := fun ν =>
    contDiff_iff_contDiffAt.2 fun x => (hγ.at oA ν hs).comp x (contDiff_prodMk_right s).contDiffAt
  have dsl : ∀ {a : X3 → ℂ}, ContDiff ℝ ∞ a → ∀ v, Continuous fun x => fderiv ℝ a x v := fun ha v =>
    (ha.continuous_fderiv (by simp)).clm_apply continuous_const
  have parts : ∀ k : Fin 3, ∫ x, γ k.succ (s, x) * fderiv ℝ h (s, x) (ek k) = -∫ x, fderiv ℝ (γ k.succ) (s, x) (ek k) * h (s, x) := fun k => by
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure X3)) (𝕜 := ℂ) (f := fun x => γ k.succ (s, x))
      (g := fun x => h (s, x)) (v := Pi.single k 1)
      (((dsl (gsl _) _).mul sl.continuous).integrable_of_hasCompactSupport csl.mul_left)
      (((gsl _).continuous.mul (dsl sl _)).integrable_of_hasCompactSupport ((csl.fderiv_apply ℝ _).mul_left))
      (((gsl _).continuous.mul sl.continuous).integrable_of_hasCompactSupport csl.mul_left)
      ((gsl _).differentiable (by simp)) (sl.differentiable (by simp))
    simpa only [slice_fderiv (dh _) k, slice_fderiv (hγ.diff oA k.succ hs) k] using this
  have c0 : Continuous fun x => fderiv ℝ h (s, x) et :=
    ((hh.continuous_fderiv (by simp)).clm_apply continuous_const).comp (by fun_prop : Continuous fun x : X3 => ((s, x) : Pt))
  have ck : ∀ k, Continuous fun x => fderiv ℝ h (s, x) (ek k) := fun k =>
    ((hh.continuous_fderiv (by simp)).clm_apply continuous_const).comp (by fun_prop : Continuous fun x : X3 => ((s, x) : Pt))
  have gk : ∀ ν v, Continuous fun x => fderiv ℝ (γ ν) (s, x) v := fun ν v =>
    continuous_iff_continuousAt.2 fun x =>
      (((ContinuousLinearMap.apply ℝ ℂ v).continuous.continuousAt.comp
        ((hγ.at oA ν hs).fderiv_right (m := 0) (by simp)).continuousAt).comp (f := fun x => (s, x)) (by fun_prop))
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
  have e := hγ.div (s, x) hs
  have e2 : fderiv ℝ (fun p => γ 0 p * h p) (s, x) et = γ 0 (s, x) * fderiv ℝ h (s, x) et + h (s, x) * fderiv ℝ (γ 0) (s, x) et := by
    rw [fderiv_mul' (hγ.diff oA 0 hs) (dh _)]; simp [mul_comm]
  simp only [e2, ← Finset.sum_mul]
  linear_combination (-h (s, x)) * e

/-- A current without divergence at the times `|s| < K`, away from the point `y`. -/
structure CurrentOff (K : ℝ) (y : Pt) (γ : Fin 4 → Pt → ℂ) : Prop where
  smooth : ∀ ν, ContDiffOn ℝ ∞ (γ ν) {p | |p.1| < K ∧ p ≠ y}
  div : ∀ p : Pt, |p.1| < K → p ≠ y → fderiv ℝ (γ 0) p et + ∑ k : Fin 3, fderiv ℝ (γ k.succ) p (ek k) = 0

/-- The times of the strip without the time of `y`. -/
def times (K σ : ℝ) : Set ℝ := {s | |s| < K ∧ s ≠ σ}

theorem times_open (K σ : ℝ) : IsOpen (times K σ) := (isOpen_lt continuous_abs continuous_const).inter isOpen_ne

theorem CurrentOff.at_times {K : ℝ} {y : Pt} (h : CurrentOff K y γ) : CurrentAt (times K y.1) γ :=
  ⟨fun ν => (h.smooth ν).mono fun _ hp => ⟨hp.1, fun e => hp.2 (congrArg Prod.fst e)⟩, fun p hp => h.div p hp.1 fun e => hp.2 (congrArg Prod.fst e)⟩

/-- The charge with the cutoff function `χ` at the time `s`. -/
def charge (γ : Fin 4 → Pt → ℂ) (χ : X3 → ℂ) (s : ℝ) : ℂ := ∫ x, γ 0 (s, x) * χ x

/-- The flux through the sides. -/
def sides (γ : Fin 4 → Pt → ℂ) (χ : X3 → ℂ) (s : ℝ) : ℂ := ∫ x, ∑ k : Fin 3, γ k.succ (s, x) * fderiv ℝ χ x (Pi.single k 1)

theorem flux_space (χ : X3 → ℂ) (hχ : Differentiable ℝ χ) (p : Pt) :
    flux γ (fun p => χ p.2) p = ∑ k : Fin 3, γ k.succ p * fderiv ℝ χ p.2 (Pi.single k 1) := by
  have fd (v) : fderiv ℝ (fun p : Pt => χ p.2) p v = fderiv ℝ χ p.2 v.2 := by
    have a : HasFDerivAt χ (fderiv ℝ χ p.2) p.2 := (hχ p.2).hasFDerivAt
    have := (a.comp p (hasFDerivAt_snd (𝕜 := ℝ))).fderiv
    rw [show (fun p : Pt => χ p.2) = χ ∘ Prod.snd from rfl, this]; simp
  simp [flux, fd, et, ek]

/-- The charge changes by the flux through the sides. -/
theorem charge_deriv {K : ℝ} {y : Pt} (hγ : CurrentOff K y γ) {χ : X3 → ℂ} (hχ : ContDiff ℝ ∞ χ) (cχ : HasCompactSupport χ) {s : ℝ}
    (hs : s ∈ times K y.1) : HasDerivAt (charge γ χ) (sides γ χ s) s := by
  have := slice_deriv (times_open K y.1) hγ.at_times (h := fun p => χ p.2) (hχ.comp contDiff_snd) (S := tsupport χ) cχ
    (fun p hp => image_eq_zero_of_nmem_tsupport hp) hs
  simp only [flux_space χ (hχ.differentiable (by simp))] at this
  exact this

/-- **The flux is the jump of the charge.** The cutoff function is a product. -/
theorem flux_jump {K : ℝ} {y : Pt} (hγ : CurrentOff K y γ) {χ : X3 → ℂ} (hχ : ContDiff ℝ ∞ χ) (cχ : HasCompactSupport χ)
    (χ1 : ∀ᶠ x in 𝓝 y.2, χ x = 1) {θ : ℝ → ℂ} (hθ : ContDiff ℝ ∞ θ) (cθ : HasCompactSupport θ) (θK : tsupport θ ⊆ {s | |s| < K})
    (θ1 : ∀ᶠ s in 𝓝 y.1, θ s = 1) :
    Continuous (flux γ fun p => θ p.1 * χ p.2) ∧ HasCompactSupport (flux γ fun p => θ p.1 * χ p.2) ∧
    Tendsto (fun ε : ℝ => charge γ χ (y.1 - ε) - charge γ χ (y.1 + ε)) (𝓝[>] 0) (𝓝 (∫ p, flux γ (fun p => θ p.1 * χ p.2) p)) := by
  set h : Pt → ℂ := fun p => θ p.1 * χ p.2 with hdef
  have hh : ContDiff ℝ ∞ h := (hθ.comp contDiff_fst).mul (hχ.comp contDiff_snd)
  have hc : HasCompactSupport h := HasCompactSupport.intro (cθ.isCompact.prod cχ.isCompact) fun p hp => by
    by_cases a : p.1 ∈ tsupport θ
    · have b : p.2 ∉ tsupport χ := fun b => hp ⟨a, b⟩
      simp [hdef, image_eq_zero_of_nmem_tsupport b]
    · simp [hdef, image_eq_zero_of_nmem_tsupport a]
  have out (p : Pt) (hp : p.1 ∉ tsupport θ) : h =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [((isClosed_tsupport θ).isOpen_compl.preimage continuous_fst).mem_nhds hp] with q hq
    simp [hdef, image_eq_zero_of_nmem_tsupport hq]
  have near : ∀ᶠ p in 𝓝 y, h p = 1 := by
    filter_upwards [(continuous_fst.tendsto y).eventually θ1, (continuous_snd.tendsto y).eventually χ1] with p a b
    simp [hdef, a, b]
  have cd (v : Pt) : Continuous fun p => fderiv ℝ h p v := (hh.continuous_fderiv (by simp)).clm_apply continuous_const
  have times (ν : Fin 4) (v : Pt) : Continuous fun p => γ ν p * fderiv ℝ h p v := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    have zero (e : (fun p => fderiv ℝ h p v) =ᶠ[𝓝 p] fun _ => 0) : ContinuousAt (fun p => γ ν p * fderiv ℝ h p v) p :=
      (continuousAt_const (y := (0 : ℂ))).congr (e.mono fun q hq => by simp only at hq; simp [hq])
    by_cases hp : p.1 ∈ tsupport θ
    · by_cases hy : p = y
      · refine zero ?_
        rw [hy]
        filter_upwards [near.eventually_nhds] with q hq
        have : h =ᶠ[𝓝 q] fun _ => 1 := hq
        rw [this.fderiv_eq]; simp
      · have o : IsOpen {p : Pt | |p.1| < K ∧ p ≠ y} := (isOpen_lt (by fun_prop : Continuous fun p : Pt => |p.1|) continuous_const).inter isOpen_ne
        exact ((hγ.smooth ν).contDiffAt (o.mem_nhds ⟨θK hp, hy⟩)).continuousAt.mul (cd v).continuousAt
    · refine zero ?_
      filter_upwards [(out p hp).eventually_nhds] with q hq
      have : h =ᶠ[𝓝 q] fun _ => 0 := hq
      rw [this.fderiv_eq]; simp
  have cf : Continuous (flux γ h) := (times 0 et).add (continuous_finset_sum _ fun k _ => times k.succ (ek k))
  have sf : HasCompactSupport (flux γ h) := flux_support hc
  refine ⟨cf, sf, ?_⟩
  have I : Integrable (flux γ h) := cf.integrable_of_hasCompactSupport sf
  set m : ℝ → ℂ := fun s => ∫ x, flux γ h (s, x) with hm
  set n : ℝ → ℂ := fun s => ∫ x, γ 0 (s, x) * h (s, x) with hn
  have Im : Integrable m := I.integral_prod_left
  have E : ∫ p, flux γ h p = ∫ s, m s := integral_prod _ I
  have nz (s : ℝ) (hs : s ∉ tsupport θ) : n s = 0 ∧ m s = 0 := by
    have a (x : X3) : h (s, x) = 0 := (out (s, x) hs).self_of_nhds
    have b (x : X3) : fderiv ℝ h (s, x) = 0 := by rw [(out (s, x) hs).fderiv_eq]; simp
    simp [hn, hm, a, flux, b]
  have dn (s : ℝ) (hs : s ≠ y.1) : HasDerivAt n (m s) s := by
    by_cases hθ : s ∈ tsupport θ
    · exact slice_deriv (times_open K y.1) hγ.at_times hh (S := tsupport χ) cχ
        (fun p hp => by simp [hdef, image_eq_zero_of_nmem_tsupport hp]) ⟨θK hθ, hs⟩
    · rw [(nz s hθ).2]
      refine (hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport θ).isOpen_compl.mem_nhds hθ] with t ht using (nz t ht).1
  obtain ⟨B, hB⟩ := cθ.isCompact.isBounded.exists_norm_le
  have far : ∀ s, B < |s| → n s = 0 := fun s hs => (nz s fun q => absurd (hB s q) (not_le.2 hs)).1
  have top : Tendsto n atTop (𝓝 0) := tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_gt_atTop B] with s hs using (far s (hs.trans_le (le_abs_self s))).symm
  have bot : Tendsto n atBot (𝓝 0) := tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_lt_atBot (-B)] with s hs using (far s (by linarith [neg_le_abs s])).symm
  have step : ∀ ε > 0, n (y.1 - ε) - n (y.1 + ε) = (∫ s, m s) - ∫ s in (y.1 - ε)..(y.1 + ε), m s := fun ε e0 => by
    have a1 : ∫ s in Ioi (y.1 + ε), m s = 0 - n (y.1 + ε) :=
      integral_Ioi_of_hasDerivAt_of_tendsto' (fun s hs => dn s (by have := mem_Ici.1 hs; intro e; linarith)) Im.integrableOn top
    have a2 : ∫ s in Iic (y.1 - ε), m s = n (y.1 - ε) - 0 :=
      integral_Iic_of_hasDerivAt_of_tendsto' (fun s hs => dn s (by have := mem_Iic.1 hs; intro e; linarith)) Im.integrableOn bot
    have a3 : (∫ s in Iic (y.1 + ε), m s) + ∫ s in Ioi (y.1 + ε), m s = ∫ s, m s := intervalIntegral.integral_Iic_add_Ioi Im.integrableOn Im.integrableOn
    have a4 : (∫ s in Iic (y.1 + ε), m s) - ∫ s in Iic (y.1 - ε), m s = ∫ s in (y.1 - ε)..(y.1 + ε), m s :=
      intervalIntegral.integral_Iic_sub_Iic Im.integrableOn Im.integrableOn
    linear_combination -a4 - a1 - a2 + a3
  have lim1 : Tendsto (fun ε : ℝ => ∫ s in (y.1 - ε)..(y.1 + ε), m s) (𝓝 0) (𝓝 0) := by
    have c := intervalIntegral.continuous_primitive (fun a b => Im.intervalIntegrable (a := a) (b := b)) 0
    have t : Tendsto (fun ε : ℝ => (∫ s in (0 : ℝ)..(y.1 + ε), m s) - ∫ s in (0 : ℝ)..(y.1 - ε), m s) (𝓝 0) (𝓝 0) := by
      have := ((c.comp (by fun_prop : Continuous fun ε : ℝ => y.1 + ε)).tendsto 0).sub ((c.comp (by fun_prop : Continuous fun ε : ℝ => y.1 - ε)).tendsto 0)
      simpa using this
    refine t.congr fun ε => ?_
    rw [intervalIntegral.integral_interval_sub_left Im.intervalIntegrable Im.intervalIntegrable]
  have all := (tendsto_const_nhds (x := ∫ s, m s)).sub lim1
  rw [sub_zero] at all
  rw [E]
  have t1 : ∀ᶠ ε : ℝ in 𝓝 0, θ (y.1 - ε) = 1 := (Continuous.tendsto' (by fun_prop : Continuous fun ε : ℝ => y.1 - ε) 0 y.1 (by simp)).eventually θ1
  have t2 : ∀ᶠ ε : ℝ in 𝓝 0, θ (y.1 + ε) = 1 := (Continuous.tendsto' (by fun_prop : Continuous fun ε : ℝ => y.1 + ε) 0 y.1 (by simp)).eventually θ1
  refine (all.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds t1, nhdsWithin_le_nhds t2] with ε e0 h1 h2
  rw [← step ε e0]
  simp [hn, hdef, h1, h2, charge]

end WardReal
