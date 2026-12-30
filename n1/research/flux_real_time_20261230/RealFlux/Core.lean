import RealFlux.Holo
import RealFlux.Slices

/-! # From the slices to real time

`wp` and `wm` are the two orders of the two-point function, holomorphic in the upper and in the lower half plane of the time. On the imaginary
axis both are the charge density `γ 0`. The other components of the current are holomorphic in the strip `|Re z| < |x|`. -/

noncomputable section

open scoped Topology ContDiff
open MeasureTheory Filter Set Function Complex

namespace RealFlux

/-- The length in space. -/
def r3 (x : X3) : ℝ := √(∑ k, x k ^ 2)

theorem r3_norm (x : X3) : r3 x = ‖(WithLp.equiv 2 X3).symm x‖ := by
  rw [EuclideanSpace.norm_eq]; simp [r3]

theorem r3_nonneg (x : X3) : 0 ≤ r3 x := Real.sqrt_nonneg _
theorem r3_zero : r3 0 = 0 := by simp [r3]
theorem r3_add (x y : X3) : r3 (x + y) ≤ r3 x + r3 y := by
  simp only [r3_norm]; exact norm_add_le _ _
theorem r3_continuous : Continuous r3 := by unfold r3; fun_prop
theorem r3_ne {x : X3} (h : 0 < r3 x) : x ≠ 0 := fun e => by simp [e, r3_zero] at h

/-- The two orders and the continuation of the space components. -/
structure Sides (γ : Fin 4 → Pt → ℂ) (wp wm : ℂ → X3 → ℂ) (E : Fin 3 → ℂ → X3 → ℂ) : Prop where
  wp_cont : ContinuousOn (uncurry wp) {p | 0 < p.1.im}
  wm_cont : ContinuousOn (uncurry wm) {p | p.1.im < 0}
  wp_holo : ∀ x, DifferentiableOn ℂ (fun z => wp z x) {z | 0 < z.im}
  wm_holo : ∀ x, DifferentiableOn ℂ (fun z => wm z x) {z | z.im < 0}
  wp_axis : ∀ (s : ℝ) x, 0 < s → wp (s * I) x = γ 0 (s, x)
  wm_axis : ∀ (s : ℝ) x, s < 0 → wm (s * I) x = γ 0 (s, x)
  E_cont : ∀ k, ContinuousOn (uncurry (E k)) {p | |p.1.re| < r3 p.2}
  E_holo : ∀ k x, DifferentiableOn ℂ (fun z => E k z x) {z | |z.re| < r3 x}
  E_axis : ∀ k (s : ℝ) x, x ≠ 0 → E k (s * I) x = γ k.succ (s, x)

variable {γ : Fin 4 → Pt → ℂ} {wp wm : ℂ → X3 → ℂ} {E : Fin 3 → ℂ → X3 → ℂ}

/-- The part of `S` where `ψ` may change. -/
def shell (S : Set X3) (R : ℝ) : Set X3 := S ∩ {x | R ≤ r3 x}

theorem shell_compact {S : Set X3} (hS : IsCompact S) (R : ℝ) : IsCompact (shell S R) :=
  hS.inter_right (isClosed_le continuous_const r3_continuous)

/-- The flux through the sides of the cylinder over `ψ`. -/
def edge (E : Fin 3 → ℂ → X3 → ℂ) (ψ : X3 → ℂ) (A : Set X3) (z : ℂ) : ℂ :=
  ∫ x in A, ∑ k : Fin 3, E k z x * fderiv ℝ ψ x (Pi.single k 1)

/-- A smooth function on space with support in `S` that is `c` up to the distance `R`. -/
structure Cut (S : Set X3) (R : ℝ) (ψ : X3 → ℂ) (c : ℂ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  off : ∀ x, x ∉ S → ψ x = 0
  inner : ∀ x, r3 x ≤ R → ψ x = c

theorem Cut.flat {S : Set X3} {R : ℝ} {ψ : X3 → ℂ} {c : ℂ} (h : Cut S R ψ c) (hS : IsClosed S) {x : X3} (hx : x ∉ shell S R) :
    fderiv ℝ ψ x = 0 := by
  by_cases h' : x ∈ S
  · have lt : r3 x < R := not_le.1 fun q => hx ⟨h', q⟩
    have : ψ =ᶠ[𝓝 x] fun _ => c := by
      filter_upwards [r3_continuous.continuousAt.eventually_lt continuousAt_const lt] with y hy using h.inner y hy.le
    rw [this.fderiv_eq]; simp
  · have : ψ =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hS.isOpen_compl.mem_nhds h'] with y hy using h.off y hy
    rw [this.fderiv_eq]; simp

section one
variable {S : Set X3} {R : ℝ} {ψ : X3 → ℂ} {c : ℂ}

theorem edge_holo (h : Sides γ wp wm E) (hS : IsCompact S) (hψ : Cut S R ψ c) :
    DifferentiableOn ℂ (edge E ψ (shell S R)) {z | |z.re| < R} := by
  have cd : ∀ k : Fin 3, Continuous fun x => fderiv ℝ ψ x (Pi.single k 1) := fun k =>
    (hψ.smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  refine holo_integral (Φ := fun z x => ∑ k : Fin 3, E k z x * fderiv ℝ ψ x (Pi.single k 1))
    (isOpen_lt (by fun_prop) continuous_const) (shell_compact hS R) volume ?_ fun x hx => ?_
  · refine continuousOn_finset_sum _ fun k _ => ((h.E_cont k).mono fun p hp => ?_).mul ((cd k).comp continuous_snd).continuousOn
    exact (show |p.1.re| < R from hp.1).trans_le hp.2.2
  · exact DifferentiableOn.sum fun k _ => ((h.E_holo k x).mono fun z hz => (show |z.re| < R from hz).trans_le hx.2).mul_const _

/-- In each half plane the derivative of the charge is the flux through the sides. -/
theorem charge_deriv (hγ : Current γ) (h : Sides γ wp wm E) (hS : IsCompact S) (hψ : Cut S R ψ c) (hR : 0 < R)
    {H : Set ℂ} (oH : IsOpen H) (cH : Convex ℝ H) {w : ℂ → X3 → ℂ} (wc : ContinuousOn (uncurry w) {p | p.1 ∈ H})
    (wh : ∀ x, DifferentiableOn ℂ (fun z => w z x) H) (wa : ∀ (s : ℝ) x, (s * I : ℂ) ∈ H → w (s * I) x = γ 0 (s, x))
    (H0 : ∀ s : ℝ, (s * I : ℂ) ∈ H → s ≠ 0) {s₀ : ℝ} (hs : (s₀ * I : ℂ) ∈ H) :
    ∀ z ∈ H, |z.re| < R → HasDerivAt (fun z => ∫ x, w z x * ψ x) (-I * edge E ψ (shell S R) z) z := by
  have hn : DifferentiableOn ℂ (fun z => ∫ x, w z x * ψ x) H := by
    refine (holo_integral (Φ := fun z x => w z x * ψ x) oH hS volume ?_ fun x _ => (wh x).mul_const _).congr fun z _ =>
      (integral_on fun x hx => by simp [hψ.off x hx]).symm
    exact (wc.mono fun p hp => hp.1).mul (hψ.smooth.continuous.comp continuous_snd).continuousOn
  let U : Set ℂ := H ∩ {z | |z.re| < R}
  have oU : IsOpen U := oH.inter (isOpen_lt (by fun_prop) continuous_const)
  have cU : Convex ℝ U := by
    refine cH.inter ?_
    have : {z : ℂ | |z.re| < R} = Complex.reLm ⁻¹' Metric.ball 0 R := by ext z; simp
    rw [this]; exact (convex_ball _ _).linear_preimage _
  have eq : EqOn (deriv fun z => ∫ x, w z x * ψ x) (fun z => -I * edge E ψ (shell S R) z) U := by
    refine eq_of_axis oU cU.isPreconnected ((hn.deriv oH).mono inter_subset_left)
      (((edge_holo h hS hψ).mono inter_subset_right).const_mul _) (s₀ := s₀) ⟨hs, by simpa using hR⟩ ?_
    have ev : ∀ᶠ s : ℝ in 𝓝 s₀, (s * I : ℂ) ∈ H := (Continuous.tendsto (f := fun s : ℝ => (s * I : ℂ)) (by fun_prop) s₀).eventually (oH.mem_nhds hs)
    filter_upwards [ev] with s hsH
    have s0 := H0 s hsH
    have d1 : HasDerivAt (fun s : ℝ => ∫ x, w (s * I) x * ψ x) (deriv (fun z => ∫ x, w z x * ψ x) (s * I) * I) s := by
      have a := (hn.differentiableAt (oH.mem_nhds hsH)).hasDerivAt
      have b : HasDerivAt (fun s : ℝ => (s * I : ℂ)) I s := by simpa using (hasDerivAt_id s).ofReal_comp.mul_const I
      exact a.comp s b
    have d2 := slice_deriv hγ (h := fun p => ψ p.2) (hψ.smooth.comp contDiff_snd) hS (fun p hp => hψ.off _ hp) s0
    have d3 : HasDerivAt (fun s : ℝ => ∫ x, w (s * I) x * ψ x) (∫ x, flux γ (fun p => ψ p.2) (s, x)) s := by
      refine d2.congr_of_eventuallyEq ?_
      filter_upwards [(Continuous.tendsto (f := fun s : ℝ => (s * I : ℂ)) (by fun_prop) s).eventually (oH.mem_nhds hsH)] with t ht
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only [wa t x ht])
    have e := d1.unique d3
    have fd : ∀ (x : X3) v, fderiv ℝ (fun p : Pt => ψ p.2) (s, x) v = fderiv ℝ ψ x v.2 := fun x v => by
      have a : HasFDerivAt ψ (fderiv ℝ ψ x) ((s, x) : Pt).2 := (hψ.smooth.differentiable (by simp) x).hasFDerivAt
      have := (a.comp ((s, x) : Pt) (hasFDerivAt_snd (𝕜 := ℝ))).fderiv
      rw [show (fun p : Pt => ψ p.2) = ψ ∘ Prod.snd from rfl, this]; simp
    have e2 : ∫ x, flux γ (fun p => ψ p.2) (s, x) = edge E ψ (shell S R) (s * I) := by
      unfold edge
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := shell S R)]
      · refine setIntegral_congr_fun (shell_compact hS R).measurableSet fun x hx => ?_
        have x0 : x ≠ 0 := r3_ne (hR.trans_le hx.2)
        simp [flux, fd, et, ek, h.E_axis _ s x x0]
      · intro x hx
        simp [flux, fd, hψ.flat hS.isClosed hx]
    rw [e2] at e
    linear_combination (-I) * e + (deriv (fun z => ∫ x, w z x * ψ x) (s * I)) * I_mul_I
  intro z hz hzR
  have a := (hn.differentiableAt (oH.mem_nhds hz)).hasDerivAt
  rwa [eq ⟨hz, hzR⟩] at a

theorem charge_line (hγ : Current γ) (h : Sides γ wp wm E) (hS : IsCompact S) (hψ : Cut S R ψ c) (hR : 0 < R)
    {H : Set ℂ} (oH : IsOpen H) (cH : Convex ℝ H) {w : ℂ → X3 → ℂ} (wc : ContinuousOn (uncurry w) {p | p.1 ∈ H})
    (wh : ∀ x, DifferentiableOn ℂ (fun z => w z x) H) (wa : ∀ (s : ℝ) x, (s * I : ℂ) ∈ H → w (s * I) x = γ 0 (s, x))
    (H0 : ∀ s : ℝ, (s * I : ℂ) ∈ H → s ≠ 0) {e : ℝ} (he : ∀ t : ℝ, (t + e * I : ℂ) ∈ H) {t : ℝ} (ht : |t| < R) :
    ∫ x, w (t + e * I) x * ψ x = (∫ x, w (e * I) x * ψ x) + ∫ v in (0 : ℝ)..t, -I * edge E ψ (shell S R) (v + e * I) := by
  have hs : (e * I : ℂ) ∈ H := by simpa using he 0
  have small : ∀ v ∈ uIcc 0 t, |v| < R := fun v hv => by
    have := abs_sub_left_of_mem_uIcc hv
    simp only [sub_zero] at this
    exact this.trans_lt ht
  have line : ∀ v : ℝ, HasDerivAt (fun v : ℝ => (v + e * I : ℂ)) 1 v := fun v => by
    simpa using (hasDerivAt_id v).ofReal_comp.add_const (e * I : ℂ)
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (f := fun v : ℝ => ∫ x, w (v + e * I) x * ψ x)
    (f' := fun v => -I * edge E ψ (shell S R) (v + e * I)) (fun v hv => by
      have := (charge_deriv hγ h hS hψ hR oH cH wc wh wa H0 hs (v + e * I) (he v) (by simpa using small v hv)).comp v (line v)
      simpa using this) (by
      refine ContinuousOn.intervalIntegrable (continuousOn_const.mul ((edge_holo h hS hψ).continuousOn.comp (by fun_prop) fun v hv => ?_))
      simpa using small v hv)
  simp only [ofReal_zero, zero_add] at key
  rw [key]; ring

/-- The commutator at the time `t` is the one at the time zero plus an error from the edge of `ψ`. -/
theorem commutator (hγ : Current γ) (h : Sides γ wp wm E) (hS : IsCompact S) (hψ : Cut S R ψ c) (hR : 0 < R) {e : ℝ} (he : 0 < e)
    {t : ℝ} (ht : |t| < R) :
    (∫ x, wp (t + e * I) x * ψ x) - ∫ x, wm (t - e * I) x * ψ x = ((∫ x, γ 0 (e, x) * ψ x) - ∫ x, γ 0 (-e, x) * ψ x) +
      ∫ v in (0 : ℝ)..t, -I * (edge E ψ (shell S R) (v + e * I) - edge E ψ (shell S R) (v - e * I)) := by
  have oU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have oL : IsOpen {z : ℂ | z.im < 0} := isOpen_lt continuous_im continuous_const
  have a := charge_line hγ h hS hψ hR oU (convex_halfSpace_im_gt 0) h.wp_cont h.wp_holo (fun s x hs => h.wp_axis s x (by simpa using hs))
    (fun s hs => (show 0 < s by simpa using hs).ne') (e := e) (fun t => by simpa using he) ht
  have b := charge_line hγ h hS hψ hR oL (convex_halfSpace_im_lt 0) h.wm_cont h.wm_holo (fun s x hs => h.wm_axis s x (by simpa using hs))
    (fun s hs => (show s < 0 by simpa using hs).ne) (e := -e) (fun t => by simpa using he) ht
  have small : ∀ v ∈ uIcc 0 t, |v| < R := fun v hv => by
    have := abs_sub_left_of_mem_uIcc hv
    simp only [sub_zero] at this
    exact this.trans_lt ht
  have int : ∀ u : ℝ, IntervalIntegrable (fun v : ℝ => -I * edge E ψ (shell S R) (v + u * I)) volume 0 t := fun u =>
    ContinuousOn.intervalIntegrable (continuousOn_const.mul ((edge_holo h hS hψ).continuousOn.comp (by fun_prop) fun v hv => by
      simpa using small v hv))
  simp only [h.wp_axis e _ he] at a
  simp only [h.wm_axis (-e) _ (by linarith)] at b
  have sg : ∀ v : ℝ, (v - e * I : ℂ) = v + ((-e : ℝ) : ℂ) * I := fun v => by push_cast; ring
  simp only [sg, mul_sub]
  rw [a, b, intervalIntegral.integral_sub (int e) (int (-e))]
  ring

end one

end RealFlux
