import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.RealDeriv

/-!
# A symmetric semigroup on a semi-inner product space

If the matrix elements stay bounded, the semigroup is a contraction (`Semi.contr`), the functions `t ↦ ⟪x, T t x⟫` are completely
monotone (`Semi.mono`), and all matrix elements have derivatives bounded by the norms (`Semi.bound`).
-/

noncomputable section
open scoped ContDiff Topology
open Filter Set

namespace Recon.Contr

/-! ## Functions of one variable -/

theorem hasDeriv {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Ioi 0)) (l : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (iteratedDeriv l g) (iteratedDeriv (l + 1) g t) t := by
  rw [iteratedDeriv_succ]
  have hc : ContDiffAt ℝ ∞ g t := hg.contDiffAt (Ioi_mem_nhds ht)
  have h := (contDiffWithinAt_univ.2 hc).differentiableWithinAt_iteratedDerivWithin (m := l)
    (by exact_mod_cast ENat.coe_lt_top l) (by simpa using uniqueDiffOn_univ)
  rw [iteratedDerivWithin_univ, differentiableWithinAt_univ] at h
  exact h.hasDerivAt

/-- Nonnegative second differences give a nonnegative second derivative. -/
theorem second {G G' G'' : ℝ → ℝ} (h1 : ∀ t, 0 < t → HasDerivAt G (G' t) t) (h2 : ∀ t, 0 < t → HasDerivAt G' (G'' t) t)
    (hc : ∀ t, 0 < t → ContinuousAt G'' t) (hd : ∀ t h, 0 < t → 0 < h → 0 ≤ G t - 2 * G (t + h) + G (t + 2 * h))
    {t : ℝ} (ht : 0 < t) : 0 ≤ G'' t := by
  by_contra hn
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 ((hc t ht).eventually_lt continuousAt_const (not_le.1 hn))
  have hs : StrictConcaveOn ℝ (Icc t (t + 2 * (δ / 3))) G := by
    refine strictConcaveOn_of_deriv2_neg' (convex_Icc _ _) (fun x hx => (h1 x (ht.trans_le hx.1)).continuousAt.continuousWithinAt) fun x hx => ?_
    have hx0 : 0 < x := ht.trans_le hx.1
    have e : deriv G =ᶠ[𝓝 x] G' := by filter_upwards [Ioi_mem_nhds hx0] with s hs using (h1 s hs).deriv
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id]
    rw [e.deriv_eq, (h2 x hx0).deriv]
    refine hb ?_
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]
  have := hs.2 (show t ∈ Icc t (t + 2 * (δ / 3)) from ⟨le_rfl, by linarith⟩)
    (show t + 2 * (δ / 3) ∈ Icc t (t + 2 * (δ / 3)) from ⟨by linarith, le_rfl⟩)
    (by linarith) (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at this
  rw [show 1 / 2 * t + 1 / 2 * (t + 2 * (δ / 3)) = t + δ / 3 by ring] at this
  linarith [hd t (δ / 3) ht (by positivity)]

/-- The constants of the derivative bound. -/
def con : ℕ → ℝ → ℝ
  | 0, _ => 1
  | l + 1, t => 2 / t * con l (t / 2)

theorem con_nonneg (l : ℕ) : ∀ t, 0 < t → 0 ≤ con l t := by
  induction l with
  | zero => intro t _; simp [con]
  | succ l ih => intro t ht; exact mul_nonneg (by positivity) (ih _ (by positivity))

/-- Bounds on the derivatives of a completely monotone function. -/
theorem monoBound {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Ioi 0)) (hp : ∀ l t, 0 < t → 0 ≤ (-1) ^ l * iteratedDeriv l g t) {A : ℝ}
    (hA : ∀ t, 0 < t → g t ≤ A) (l : ℕ) : ∀ t, 0 < t → (-1) ^ l * iteratedDeriv l g t ≤ con l t * A := by
  induction l with
  | zero => intro t ht; simpa [con] using hA t ht
  | succ l ih =>
    intro t ht
    have ha : AntitoneOn (fun t => (-1) ^ (l + 1) * iteratedDeriv (l + 1) g t) (Ioi 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
        (fun x hx => ((hasDeriv hg (l + 1) hx).const_mul _).continuousAt.continuousWithinAt)
        (fun x hx => ((hasDeriv hg (l + 1) (by simpa using hx)).const_mul _).differentiableAt.differentiableWithinAt) fun x hx => ?_
      have hx : 0 < x := by simpa using hx
      rw [((hasDeriv hg (l + 1) hx).const_mul _).deriv]
      have := hp (l + 2) x hx
      rw [pow_succ] at this; linarith
    obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope (fun t => (-1) ^ l * iteratedDeriv l g t) (fun t => (-1) ^ l * iteratedDeriv (l + 1) g t)
      (show t / 2 < t by linarith) (fun x hx => ((hasDeriv hg l (by linarith [hx.1])).const_mul _).continuousAt.continuousWithinAt)
      (fun x hx => (hasDeriv hg l (by linarith [hx.1])).const_mul _)
    have h1 := ha (show c ∈ Ioi (0 : ℝ) from by have := hc.1; simp only [mem_Ioi]; linarith) (show t ∈ Ioi (0 : ℝ) from ht) hc.2.le
    have h2 := ih (t / 2) (by linarith)
    have h3 := hp l t ht
    simp only [pow_succ] at h1 ⊢
    rw [eq_div_iff (by linarith)] at e
    simp only [con]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ ht]
    nlinarith

/-! ## The semigroup -/

variable {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℂ V]

local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

/-- A symmetric semigroup with bounded and smooth matrix elements. -/
structure Semi (T : ℝ → V →ₗ[ℂ] V) : Prop where
  zero : ∀ x, T 0 x = x
  add : ∀ s t, 0 ≤ s → 0 ≤ t → ∀ x, T s (T t x) = T (s + t) x
  symm : ∀ t, 0 ≤ t → ∀ x y, ⟪T t x, y⟫ = ⟪x, T t y⟫
  bdd : ∀ x y, ∃ C : ℝ, ∀ t, 0 ≤ t → ‖⟪x, T t y⟫‖ ≤ C
  smooth : ∀ x y, ContDiffOn ℝ ∞ (fun t => ⟪x, T t y⟫) (Ioi 0)

namespace Semi
variable {T : ℝ → V →ₗ[ℂ] V} (H : Semi T)
include H

theorem half {t : ℝ} (ht : 0 ≤ t) (x : V) : ⟪x, T (2 * t) x⟫ = ((‖T t x‖ ^ 2 : ℝ) : ℂ) := by
  rw [two_mul, ← H.add t t ht ht, ← H.symm t ht, inner_self_eq_norm_sq_to_K]; norm_cast

theorem contr {t : ℝ} (ht : 0 ≤ t) (x : V) : ‖T t x‖ ≤ ‖x‖ := by
  have sq {t : ℝ} (ht : 0 ≤ t) : ‖T t x‖ ^ 2 ≤ ‖x‖ * ‖T (2 * t) x‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) x (T (2 * t) x)
    rwa [H.half ht, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at this
  obtain ⟨C, hC⟩ := H.bdd x x
  have hb {t : ℝ} (ht : 0 ≤ t) : ‖T t x‖ ^ 2 ≤ C := by
    have := hC (2 * t) (by positivity)
    rwa [H.half ht, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at this
  rcases (norm_nonneg x).eq_or_lt with h0 | h0
  · have := sq ht
    rw [← h0, zero_mul] at this
    rw [← h0]; nlinarith [norm_nonneg (T t x)]
  by_contra hn
  have h1 : 1 < ‖T t x‖ / ‖x‖ := (one_lt_div h0).2 (not_le.1 hn)
  have hr (n : ℕ) : (‖T t x‖ / ‖x‖) ^ 2 ^ n ≤ ‖T (2 ^ n * t) x‖ / ‖x‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_mul]
      refine (pow_le_pow_left₀ (by positivity) ih 2).trans ?_
      rw [div_pow, div_le_div_iff₀ (by positivity) h0, show (2 : ℝ) ^ (n + 1) * t = 2 * (2 ^ n * t) by ring]
      nlinarith [sq (t := 2 ^ n * t) (by positivity)]
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt h1).eventually_gt_atTop ((C + 1) / ‖x‖)).exists
  have h2 := hn.trans_le ((pow_le_pow_right₀ h1.le (Nat.lt_two_pow_self (n := n)).le).trans (hr n))
  rw [div_lt_div_iff_of_pos_right h0] at h2
  have h3 := hb (t := 2 ^ n * t) (by positivity)
  nlinarith [sq_nonneg (‖T (2 ^ n * t) x‖ - 1), norm_nonneg (T (2 ^ n * t) x), (sq_nonneg _).trans h3]

theorem smoothRe (x : V) : ContDiffOn ℝ ∞ (fun t => (⟪x, T t x⟫).re) (Ioi 0) :=
  Complex.reCLM.contDiff.comp_contDiffOn (H.smooth x x)

theorem re_eq {t : ℝ} (ht : 0 ≤ t) (x : V) : (⟪x, T t x⟫).re = ‖T (t / 2) x‖ ^ 2 := by
  have := H.half (t := t / 2) (by positivity) x
  rw [mul_div_cancel₀ _ (two_ne_zero)] at this
  rw [this, Complex.ofReal_re]

theorem real {t : ℝ} (ht : 0 ≤ t) (x : V) : (((⟪x, T t x⟫).re : ℝ) : ℂ) = ⟪x, T t x⟫ := by
  have := H.half (t := t / 2) (by positivity) x
  rw [mul_div_cancel₀ _ (two_ne_zero)] at this
  rw [this, Complex.ofReal_re]

theorem le_sq {t : ℝ} (ht : 0 ≤ t) (x : V) : (⟪x, T t x⟫).re ≤ ‖x‖ ^ 2 := by
  rw [H.re_eq ht]; exact pow_le_pow_left₀ (norm_nonneg _) (H.contr (by positivity) x) 2

theorem diff {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h) (x : V) :
    (⟪x - T h x, T t (x - T h x)⟫).re = (⟪x, T t x⟫).re - 2 * (⟪x, T (t + h) x⟫).re + (⟪x, T (t + 2 * h) x⟫).re := by
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, H.add t h ht hh, H.symm h hh, H.symm h hh, H.add h t hh ht,
    H.add h (t + h) hh (by positivity), show h + t = t + h by ring, show h + (t + h) = t + 2 * h by ring]
  simp only [Complex.sub_re]; ring

/-- The functions `t ↦ ⟪x, T t x⟫` are completely monotone. -/
theorem mono (l : ℕ) : ∀ x t, 0 < t → 0 ≤ (-1) ^ l * iteratedDeriv l (fun t => (⟪x, T t x⟫).re) t := by
  induction l using Nat.twoStepInduction with
  | zero => intro x t ht; simp only [pow_zero, one_mul, iteratedDeriv_zero]; rw [H.re_eq ht.le]; positivity
  | one =>
    intro x t ht
    have ha : AntitoneOn (fun t => (⟪x, T t x⟫).re) (Ioi 0) := by
      intro a ha b hb hab
      have ha : 0 < a := ha
      have hb : 0 < b := hb
      simp only
      rw [H.re_eq ha.le, H.re_eq hb.le, show b / 2 = (b - a) / 2 + a / 2 by ring, ← H.add _ _ (by linarith) (by linarith)]
      exact pow_le_pow_left₀ (norm_nonneg _) (H.contr (by linarith) _) 2
    have h := hasDeriv (H.smoothRe x) 0 ht
    rw [iteratedDeriv_zero] at h
    have h' : iteratedDeriv (0 + 1) (fun t => (⟪x, T t x⟫).re) t ≤ 0 := by
      refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 h).mono_left (nhdsWithin_mono t (show Ioi t ⊆ {t}ᶜ from fun s hs => ne_of_gt hs))) ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs : t < s := hs
      rw [slope_def_field]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (ha ht (ht.trans hs) hs.le)) (by linarith)
    rw [zero_add] at h'
    rw [pow_one]; linarith
  | more l ih _ =>
    intro x t ht
    have hg := H.smoothRe x
    set g := fun t => (⟪x, T t x⟫).re with hgd
    rw [pow_add, neg_one_sq, mul_one]
    refine second (G := fun t => (-1) ^ l * iteratedDeriv l g t) (G' := fun t => (-1) ^ l * iteratedDeriv (l + 1) g t)
      (G'' := fun t => (-1) ^ l * iteratedDeriv (l + 2) g t) (fun t ht => (hasDeriv hg l ht).const_mul _)
      (fun t ht => (hasDeriv hg (l + 1) ht).const_mul _)
      (fun t ht => ((hasDeriv hg (l + 2) ht).const_mul _).continuousAt) (fun t h ht hh => ?_) ht
    have e : (fun s => (⟪x - T h x, T s (x - T h x)⟫).re) =ᶠ[𝓝 t] ((g - (2 : ℝ) • fun s => g (s + h)) + fun s => g (s + 2 * h)) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hgd]
      exact H.diff (le_of_lt hs) hh.le x
    have c0 : ContDiffAt ℝ l g t := (hg.contDiffAt (Ioi_mem_nhds ht)).of_le (by exact_mod_cast le_top)
    have c1 (r : ℝ) (hr : 0 < r) : ContDiffAt ℝ l (fun s => g (s + r)) t :=
      ContDiffAt.comp (g := g) (f := fun s => s + r) t ((hg.contDiffAt (Ioi_mem_nhds (add_pos ht hr))).of_le (by exact_mod_cast le_top))
        (contDiffAt_id.add contDiffAt_const)
    have c3 : ContDiffAt ℝ l ((2 : ℝ) • fun s => g (s + h)) t := (c1 h hh).const_smul (2 : ℝ)
    have c2 : ContDiffAt ℝ l (g - (2 : ℝ) • fun s => g (s + h)) t := c0.sub c3
    have := ih (x - T h x) t ht
    rw [e.iteratedDeriv_eq, iteratedDeriv_add c2 (c1 _ (by positivity)), iteratedDeriv_sub c0 c3,
      iteratedDeriv_const_smul (c1 h hh), iteratedDeriv_comp_add_const, iteratedDeriv_comp_add_const, smul_eq_mul] at this
    beta_reduce at this ⊢
    linarith

theorem diag (l : ℕ) {t : ℝ} (ht : 0 < t) (x : V) : ‖iteratedDeriv l (fun t => ⟪x, T t x⟫) t‖ ≤ con l t * ‖x‖ ^ 2 := by
  have h0 := H.mono l x t ht
  have h1 := monoBound (H.smoothRe x) (fun l t ht => H.mono l x t ht) (fun t ht => H.le_sq ht.le x) l t ht
  have e : iteratedDeriv l (fun t => ⟪x, T t x⟫) t = ((iteratedDeriv l (fun t => (⟪x, T t x⟫).re) t : ℝ) : ℂ) := by
    have (l : ℕ) : ∀ t, 0 < t → iteratedDeriv l (fun t => ⟪x, T t x⟫) t = ((iteratedDeriv l (fun t => (⟪x, T t x⟫).re) t : ℝ) : ℂ) := by
      induction l with
      | zero => intro t ht; simp only [iteratedDeriv_zero]; exact (H.real ht.le x).symm
      | succ l ih =>
        intro t ht
        rw [iteratedDeriv_succ, EventuallyEq.deriv_eq (f := fun t => ((iteratedDeriv l (fun t => (⟪x, T t x⟫).re) t : ℝ) : ℂ))]
        · exact (hasDeriv (H.smoothRe x) l ht).ofReal_comp.deriv
        · filter_upwards [Ioi_mem_nhds ht] with s hs using ih s hs
    exact this l t ht
  rw [e, Complex.norm_real, Real.norm_eq_abs]
  calc |iteratedDeriv l (fun t => (⟪x, T t x⟫).re) t| = |(-1) ^ l * iteratedDeriv l (fun t => (⟪x, T t x⟫).re) t| := by simp [abs_mul]
    _ ≤ _ := by rwa [abs_of_nonneg h0]

/-- Polarisation. -/
theorem polar (l : ℕ) {t : ℝ} (ht : 0 < t) (x y : V) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖iteratedDeriv l (fun t => ⟪x, T t y⟫) t‖ ≤ 4 * con l t := by
  set q : V → ℝ → ℂ := fun z t => ⟪z, T t z⟫ with hq
  have c (z : V) : ContDiffAt ℝ l (q z) t := ((H.smooth z z).contDiffAt (Ioi_mem_nhds ht)).of_le (by exact_mod_cast le_top)
  have e : (fun t => ⟪x, T t y⟫) =ᶠ[𝓝 t] (((1 / 4 : ℂ) • q (x + y) - (1 / 4 : ℂ) • q (x - y)) - (Complex.I / 4) • q (x + Complex.I • y)) +
      (Complex.I / 4) • q (x - Complex.I • y) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hs : 0 ≤ s := le_of_lt hs
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hq]
    rw [← H.symm s hs, inner_map_polarization' (T s), H.symm s hs, H.symm s hs, H.symm s hs, H.symm s hs]; ring
  have b (z : V) (a : ℂ) (ha : ‖a‖ = 1 / 4) (hz : ‖z‖ ≤ 2) : ‖a • iteratedDeriv l (q z) t‖ ≤ con l t := by
    rw [norm_smul, ha]
    have := H.diag l ht z
    have h2 : ‖z‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg z]
    nlinarith [mul_le_mul_of_nonneg_left h2 (con_nonneg l t ht)]
  have cs (a : ℂ) (z : V) : iteratedDeriv l (a • q z) t = a • iteratedDeriv l (q z) t := by
    simp only [← iteratedDerivWithin_univ]
    exact iteratedDerivWithin_const_smul (mem_univ _) uniqueDiffOn_univ a (c z).contDiffWithinAt
  have k (a : ℂ) (z : V) : ContDiffAt ℝ l (a • q z) t := (c z).const_smul a
  have sb {f g : ℝ → ℂ} (hf : ContDiffAt ℝ l f t) (hg : ContDiffAt ℝ l g t) : ContDiffAt ℝ l (f - g) t := hf.sub hg
  rw [e.iteratedDeriv_eq, iteratedDeriv_add (sb (sb (k _ _) (k _ _)) (k _ _)) (k _ _), iteratedDeriv_sub (sb (k _ _) (k _ _)) (k _ _),
    iteratedDeriv_sub (k _ _) (k _ _), cs, cs, cs, cs]
  have hI : ‖Complex.I • y‖ ≤ 1 := by rwa [norm_smul, Complex.norm_I, one_mul]
  have b1 := b (x + y) (1 / 4) (by norm_num) ((norm_add_le _ _).trans (by linarith))
  have b2 := b (x - y) (1 / 4) (by norm_num) ((norm_sub_le _ _).trans (by linarith))
  have b3 := b (x + Complex.I • y) (Complex.I / 4) (by simp) ((norm_add_le _ _).trans (by linarith))
  have b4 := b (x - Complex.I • y) (Complex.I / 4) (by simp) ((norm_sub_le _ _).trans (by linarith))
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add_right ((norm_sub_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)) _).trans ?_
  linarith

/-- The derivatives of a matrix element are bounded by the norms. -/
theorem bound (l : ℕ) {t : ℝ} (ht : 0 < t) (x y : V) : ‖iteratedDeriv l (fun t => ⟪x, T t y⟫) t‖ ≤ 4 * con l t * (‖x‖ * ‖y‖) := by
  have z (h : ‖x‖ * ‖y‖ = 0) : iteratedDeriv l (fun t => ⟪x, T t y⟫) t = 0 := by
    have e : (fun t => ⟪x, T t y⟫) =ᶠ[𝓝 t] fun _ => (0 : ℂ) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      refine norm_le_zero_iff.1 ((norm_inner_le_norm _ _).trans ?_)
      rw [← h]; exact mul_le_mul_of_nonneg_left (H.contr (le_of_lt hs) y) (norm_nonneg _)
    rw [e.iteratedDeriv_eq]
    clear e h
    induction l generalizing t with
    | zero => simp
    | succ l ih =>
      rw [iteratedDeriv_succ, EventuallyEq.deriv_eq (f := fun _ => (0 : ℂ))]
      · simp
      · filter_upwards [Ioi_mem_nhds ht] with s hs using ih hs
  by_cases h : ‖x‖ * ‖y‖ = 0
  · rw [z h, h]; simp
  have hx : ‖x‖ ≠ 0 := left_ne_zero_of_mul h
  have hy : ‖y‖ ≠ 0 := right_ne_zero_of_mul h
  have n (z : V) (hz : ‖z‖ ≠ 0) : ‖((‖z‖⁻¹ : ℝ) : ℂ) • z‖ ≤ 1 := by rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hz]
  have := H.polar l ht _ _ (n x hx) (n y hy)
  have e : (fun t => ⟪x, T t y⟫) = ((‖x‖ * ‖y‖ : ℝ) : ℂ) • fun t => ⟪((‖x‖⁻¹ : ℝ) : ℂ) • x, T t (((‖y‖⁻¹ : ℝ) : ℂ) • y)⟫ := by
    funext t
    rw [Pi.smul_apply, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, smul_eq_mul]
    have hx' : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast hx
    have hy' : (‖y‖ : ℂ) ≠ 0 := by exact_mod_cast hy
    push_cast; field_simp
  rw [e]
  have c := ((H.smooth (((‖x‖⁻¹ : ℝ) : ℂ) • x) (((‖y‖⁻¹ : ℝ) : ℂ) • y)).contDiffAt (Ioi_mem_nhds ht)).of_le
    (show (l : WithTop ℕ∞) ≤ ∞ by exact_mod_cast le_top)
  have k := iteratedDerivWithin_const_smul (mem_univ t) uniqueDiffOn_univ ((‖x‖ * ‖y‖ : ℝ) : ℂ) c.contDiffWithinAt
  simp only [iteratedDerivWithin_univ] at k
  rw [k, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right this (by positivity)

end Semi
end Recon.Contr
