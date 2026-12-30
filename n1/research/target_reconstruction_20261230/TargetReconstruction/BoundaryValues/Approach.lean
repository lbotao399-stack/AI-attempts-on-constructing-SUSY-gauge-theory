import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Complex.Liouville

/-! # A uniform bound at the boundary

`W` is holomorphic on an open set of a complex space, and the integral of a Schwartz function `f` against `W` is taken over the real space at
the distance `ε` from the boundary. `W` grows at most like a power of `1/ε`. Then the integral is bounded for `ε → 0` by a continuous function
of `f`: a derivative in `ε` can be moved to `f` by an integration by parts, and Taylor's formula from `ε = 1` removes the power. This is the
classical argument for boundary values of holomorphic functions of slow growth. -/

namespace TargetReconstruction.Boundary
open Filter MeasureTheory Complex
open scoped Topology ContDiff SchwartzMap
noncomputable section
set_option linter.unusedSectionVars false

/-! ## Taylor's formula from the point 1 -/

section Taylor
variable {a : ℕ → ℝ → ℂ}

/-- The derivative of the Taylor polynomial at `ε` with respect to the base point `t`. -/
theorem hasDerivAt_taylor {t : ℝ} (h : ∀ n, HasDerivAt (a n) (a (n+1) t) t) (ε : ℝ) (N : ℕ) :
    HasDerivAt (fun s => ∑ n ∈ Finset.range (N+1), (((ε-s)^n / n.factorial : ℝ) : ℂ) * a n s)
      ((((ε-t)^N / N.factorial : ℝ) : ℂ) * a (N+1) t) t := by
  induction N with
  | zero => simpa using h 0
  | succ N ih =>
    have hp : HasDerivAt (fun s : ℝ => (ε-s)^(N+1) / ((N+1).factorial : ℝ)) (-((ε-t)^N / N.factorial)) t := by
      have h1 : HasDerivAt (fun s : ℝ => ε - s) (-1) t := by simpa using (hasDerivAt_id t).const_sub ε
      have h2 := (h1.fun_pow (N+1)).div_const ((N+1).factorial : ℝ)
      refine h2.congr_deriv ?_
      have h3 : (N.factorial : ℝ) ≠ 0 := by positivity
      rw [Nat.factorial_succ, Nat.add_sub_cancel]
      push_cast
      field_simp
    have h4 := ih.add ((hp.ofReal_comp).mul (h (N+1)))
    have e : (fun s => ∑ n ∈ Finset.range (N+1+1), (((ε-s)^n / n.factorial : ℝ) : ℂ) * a n s) =
        (fun s => ∑ n ∈ Finset.range (N+1), (((ε-s)^n / n.factorial : ℝ) : ℂ) * a n s) +
          ((fun s => (((ε-s)^(N+1) / (N+1).factorial : ℝ) : ℂ)) * a (N+1)) := by
      funext s
      rw [Finset.sum_range_succ]
      rfl
    rw [e]
    refine h4.congr_deriv ?_
    push_cast
    ring

/-- If `aₙ' = aₙ₊₁` and `a_{N+1}` is of the order `t^{-N}`, then `a₀` is bounded on `(0,1]`. -/
theorem taylor_bound (h : ∀ n, ∀ t > 0, HasDerivAt (a n) (a (n+1) t) t) (N : ℕ) {B : ℝ}
    (hB : ∀ t, 0 < t → t ≤ 1 → ‖a (N+1) t‖ ≤ B * (t⁻¹)^N) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ‖a 0 ε‖ ≤ ∑ n ∈ Finset.range (N+1), ‖a n 1‖ + B := by
  have hB0 : 0 ≤ B := by simpa using (norm_nonneg _).trans (hB 1 one_pos le_rfl)
  let Ψ : ℝ → ℂ := fun s => ∑ n ∈ Finset.range (N+1), (((ε-s)^n / n.factorial : ℝ) : ℂ) * a n s
  have hf : ∀ n : ℕ, (1:ℝ) ≤ n.factorial := fun n => by exact_mod_cast n.factorial_pos
  have hΨε : Ψ ε = a 0 ε := by
    simp only [Ψ, Finset.sum_range_succ', sub_self]
    simp
  have hΨ1 : ‖Ψ 1‖ ≤ ∑ n ∈ Finset.range (N+1), ‖a n 1‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg (zero_le_one.trans (hf n))]
    refine mul_le_of_le_one_left (norm_nonneg _) (div_le_one_of_le₀ ?_ (zero_le_one.trans (hf n)))
    refine (pow_le_one₀ (abs_nonneg _) ?_).trans (hf n)
    rw [abs_le]; constructor <;> linarith
  have hd : ∀ s ∈ Set.Icc ε 1, ‖(((ε-s)^N / N.factorial : ℝ) : ℂ) * a (N+1) s‖ ≤ B := by
    intro s hs
    have hs0 : 0 < s := hε.trans_le hs.1
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg (zero_le_one.trans (hf N))]
    have h1 : |ε-s|^N / N.factorial ≤ s^N := by
      refine (div_le_self (by positivity) (hf N)).trans (pow_le_pow_left₀ (abs_nonneg _) ?_ N)
      rw [abs_le]; constructor <;> linarith [hs.1]
    calc |ε-s|^N / N.factorial * ‖a (N+1) s‖ ≤ s^N * (B * (s⁻¹)^N) :=
          mul_le_mul h1 (hB s hs0 hs.2) (norm_nonneg _) (by positivity)
      _ = B := by
          rw [mul_left_comm, ← mul_pow, mul_inv_cancel₀ hs0.ne', one_pow, mul_one]
  have hm := (convex_Icc ε 1).norm_image_sub_le_of_norm_hasDerivWithin_le (f := Ψ)
    (fun s hs => (hasDerivAt_taylor (fun n => h n s (hε.trans_le hs.1)) ε N).hasDerivWithinAt) hd
    (Set.right_mem_Icc.2 hε1) (Set.left_mem_Icc.2 hε1)
  have h2 : B * ‖ε - 1‖ ≤ B := by
    refine mul_le_of_le_one_right hB0 ?_
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  rw [← hΨε]
  calc ‖Ψ ε‖ = ‖Ψ 1 + (Ψ ε - Ψ 1)‖ := by rw [add_sub_cancel]
    _ ≤ ‖Ψ 1‖ + ‖Ψ ε - Ψ 1‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hΨ1 (hm.trans h2)

end Taylor

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [μ.IsAddHaarMeasure]

/-! ## Schwartz functions against functions of polynomial growth -/

section Pair

/-- The seminorm that controls the integral against a function that grows like `(1+‖x‖)^N`. -/
def weight (N : ℕ) : Seminorm ℂ 𝓢(X,ℂ) := (Finset.Iic (N + μ.integrablePower, 0)).sup (schwartzSeminormFamily ℂ X ℂ)

theorem continuous_weight (N : ℕ) : Continuous (weight μ N) :=
  Seminorm.continuous_finsetSup fun i _ => (schwartz_withSeminorms ℂ X ℂ).continuous_seminorm i

/-- The constant in this estimate. -/
def massOf (N : ℕ) : ℝ := 2^(N + μ.integrablePower) * ∫ x, (1 + ‖x‖)^(-(μ.integrablePower : ℝ)) ∂μ

theorem massOf_nonneg (N : ℕ) : 0 ≤ massOf μ N :=
  mul_nonneg (by positivity) (integral_nonneg fun x => by positivity)

variable {φ : X → ℂ} {K : ℝ} {N : ℕ}

theorem pair_pointwise (hK : 0 ≤ K) (hb : ∀ x, ‖φ x‖ ≤ K * (1 + ‖x‖)^N) (f : 𝓢(X,ℂ)) (x : X) :
    ‖f x * φ x‖ ≤ K * (2^(N + μ.integrablePower) * weight μ N f) * (1 + ‖x‖)^(-(μ.integrablePower : ℝ)) := by
  have hx : 0 < 1 + ‖x‖ := by positivity
  have h1 : (1 + ‖x‖)^(N + μ.integrablePower) * ‖f x‖ ≤ 2^(N + μ.integrablePower) * weight μ N f := by
    have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (N + μ.integrablePower, 0)) le_rfl le_rfl f x
    rwa [norm_iteratedFDeriv_zero] at this
  rw [Real.rpow_neg hx.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity), norm_mul]
  calc ‖f x‖ * ‖φ x‖ * (1 + ‖x‖)^μ.integrablePower
      ≤ ‖f x‖ * (K * (1 + ‖x‖)^N) * (1 + ‖x‖)^μ.integrablePower := by gcongr; exact hb x
    _ = K * ((1 + ‖x‖)^(N + μ.integrablePower) * ‖f x‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 hK

theorem pair_integrable (hK : 0 ≤ K) (hm : AEStronglyMeasurable φ μ) (hb : ∀ x, ‖φ x‖ ≤ K * (1 + ‖x‖)^N) (f : 𝓢(X,ℂ)) :
    Integrable (fun x => f x * φ x) μ :=
  ((Measure.integrable_pow_neg_integrablePower μ).const_mul _).mono' (f.continuous.aestronglyMeasurable.mul hm)
    (Eventually.of_forall (pair_pointwise μ hK hb f))

theorem pair_norm (hK : 0 ≤ K) (hb : ∀ x, ‖φ x‖ ≤ K * (1 + ‖x‖)^N) (f : 𝓢(X,ℂ)) :
    ‖∫ x, f x * φ x ∂μ‖ ≤ K * massOf μ N * weight μ N f := by
  refine (norm_integral_le_of_norm_le ((Measure.integrable_pow_neg_integrablePower μ).const_mul _)
    (Eventually.of_forall (pair_pointwise μ hK hb f))).trans (le_of_eq ?_)
  rw [integral_const_mul, massOf]
  ring

end Pair

/-! ## The function `W` near the boundary -/

section Approach
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- `W` is holomorphic on the open set `T`. The point `x` of the real space `X` belongs to the point `z x` of the boundary, and
`z x + ε u` lies in `T` for `ε > 0`. A step `t` in the real direction `v` is a step `i t` in the direction `u`. At the distance `ε` from the
boundary, `W` grows at most like `(ε + 1/ε)^N` and like a power of `x`. -/
structure Approach (T : Set Z) (W : Z → ℂ) (z : X → Z) (u : Z) (v : X) (C : ℝ) (N : ℕ) : Prop where
  isOpen : IsOpen T
  hol : DifferentiableOn ℂ W T
  cont : Continuous z
  line : ∀ x (t : ℝ), z (x + t • v) = z x + ((t:ℂ) * I) • u
  mem : ∀ ε : ℝ, 0 < ε → ∀ x, z x + (ε:ℂ) • u ∈ T
  nonneg : 0 ≤ C
  bound : ∀ ε : ℝ, 0 < ε → ∀ x, ‖W (z x + (ε:ℂ) • u)‖ ≤ C * (1 + ‖x‖)^N * (ε + ε⁻¹)^N

variable {T : Set Z} {W : Z → ℂ} {z : X → Z} {u : Z} {v : X} {C : ℝ} {N : ℕ} (h : Approach T W z u v C N)
include h

/-- A complex step along `u` is a step into `T` at a moved real point. -/
theorem Approach.point (x : X) (ζ : ℂ) : z x + ζ • u = z (x + ζ.im • v) + (ζ.re : ℂ) • u := by
  rw [h.line, add_assoc, ← add_smul, add_comm ((ζ.im : ℂ) * I), re_add_im]

theorem Approach.mem' (x : X) {ζ : ℂ} (hζ : 0 < ζ.re) : z x + ζ • u ∈ T := by
  rw [h.point]; exact h.mem _ hζ _

/-- `W` is holomorphic along `u`. -/
theorem Approach.hasDerivAt (x : X) {ζ : ℂ} (hζ : 0 < ζ.re) :
    HasDerivAt (fun ζ : ℂ => W (z x + ζ • u)) (fderiv ℂ W (z x + ζ • u) u) ζ := by
  have h1 : HasFDerivAt W (fderiv ℂ W (z x + ζ • u)) (z x + ζ • u) :=
    ((h.hol _ (h.mem' x hζ)).differentiableAt (h.isOpen.mem_nhds (h.mem' x hζ))).hasFDerivAt
  have h2 : HasDerivAt (fun ζ : ℂ => z x + ζ • u) u ζ := by
    simpa using ((hasDerivAt_id ζ).smul_const u).const_add (z x)
  exact h1.comp_hasDerivAt ζ h2

/-- The derivative with respect to the distance. -/
theorem Approach.hasDerivAt_real (x : X) {ε : ℝ} (hε : 0 < ε) :
    HasDerivAt (fun ε : ℝ => W (z x + (ε:ℂ) • u)) (fderiv ℂ W (z x + (ε:ℂ) • u) u) ε :=
  (h.hasDerivAt x (ζ := (ε:ℂ)) (by simpa using hε)).comp_ofReal

/-- The derivative in the real direction `v` is `i` times the derivative with respect to the distance. -/
theorem Approach.hasLineDerivAt (x : X) {ε : ℝ} (hε : 0 < ε) :
    HasLineDerivAt ℝ (fun x => W (z x + (ε:ℂ) • u)) (fderiv ℂ W (z x + (ε:ℂ) • u) u * I) x v := by
  have h1 : HasDerivAt (fun s : ℂ => (ε:ℂ) + s * I) I ((0:ℝ):ℂ) := by
    simpa using ((hasDerivAt_id ((0:ℝ):ℂ)).mul_const I).const_add (ε:ℂ)
  have h2 : HasDerivAt (fun ζ : ℂ => W (z x + ζ • u)) (fderiv ℂ W (z x + (ε:ℂ) • u) u) ((ε:ℂ) + ((0:ℝ):ℂ) * I) := by
    have := h.hasDerivAt x (ζ := (ε:ℂ)) (by simpa using hε)
    simpa using this
  have h3 := (h2.comp ((0:ℝ):ℂ) h1).comp_ofReal
  have e : (fun t : ℝ => W (z (x + t • v) + (ε:ℂ) • u)) =
      fun t : ℝ => ((fun ζ : ℂ => W (z x + ζ • u)) ∘ fun s : ℂ => (ε:ℂ) + s * I) (t:ℂ) := by
    funext t
    change _ = W (z x + ((ε:ℂ) + (t:ℂ) * I) • u)
    rw [h.line, add_smul, add_assoc, add_comm (((t:ℂ) * I) • u)]
  change HasDerivAt (fun t : ℝ => W (z (x + t • v) + (ε:ℂ) • u)) _ 0
  rw [e]
  exact h3

/-- `W` at the distance `ε` as a function on the real space is continuous. -/
theorem Approach.continuous {ε : ℝ} (hε : 0 < ε) : Continuous fun x => W (z x + (ε:ℂ) • u) :=
  h.hol.continuousOn.comp_continuous (h.cont.add continuous_const) fun x => h.mem ε hε x

/-- Cauchy's estimate: the derivative grows like the same power of `x`, uniformly near `ε₀`. -/
theorem Approach.deriv_bound {ε₀ : ℝ} (h0 : 0 < ε₀) : ∃ K : ℝ, 0 ≤ K ∧ ∀ ε ∈ Metric.ball ε₀ (ε₀/2), ∀ x,
    ‖fderiv ℂ W (z x + (ε:ℂ) • u) u‖ ≤ K * (1 + ‖x‖)^N := by
  set R := ε₀/4 with hR
  have hR0 : 0 < R := by positivity
  refine ⟨C * (1 + R * ‖v‖)^N * (2*ε₀ + R⁻¹)^N / R, by have := h.nonneg; positivity, fun ε hε x => ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hε
  have hre : ∀ ζ ∈ Metric.closedBall (ε:ℂ) R, R ≤ ζ.re ∧ ζ.re ≤ 2*ε₀ ∧ |ζ.im| ≤ R := by
    intro ζ hζ
    rw [Metric.mem_closedBall, dist_eq_norm] at hζ
    have h1 := (abs_re_le_norm _).trans hζ
    have h2 := (abs_im_le_norm _).trans hζ
    rw [sub_re, ofReal_re, abs_le] at h1
    rw [sub_im, ofReal_im, sub_zero] at h2
    exact ⟨by linarith [hε.1, h1.1], by linarith [hε.2, h1.2], h2⟩
  have hd : DifferentiableOn ℂ (fun ζ : ℂ => W (z x + ζ • u)) {ζ | 0 < ζ.re} := fun ζ hζ =>
    (h.hasDerivAt x hζ).differentiableAt.differentiableWithinAt
  have hs : Metric.closedBall (ε:ℂ) R ⊆ {ζ | 0 < ζ.re} := fun ζ hζ => hR0.trans_le (hre ζ hζ).1
  have hb : ∀ ζ ∈ Metric.sphere (ε:ℂ) R, ‖W (z x + ζ • u)‖ ≤ C * (1 + R * ‖v‖)^N * (2*ε₀ + R⁻¹)^N * (1 + ‖x‖)^N := by
    intro ζ hζ
    obtain ⟨h1,h2,h3⟩ := hre ζ (Metric.sphere_subset_closedBall hζ)
    have h4 : 0 < ζ.re := hR0.trans_le h1
    have h5 : 1 + ‖x + ζ.im • v‖ ≤ (1 + R * ‖v‖) * (1 + ‖x‖) := by
      have h6 : ‖x + ζ.im • v‖ ≤ ‖x‖ + R * ‖v‖ := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
      have h7 : 0 ≤ R * ‖v‖ * ‖x‖ := by positivity
      linarith
    have h8 : ζ.re + ζ.re⁻¹ ≤ 2*ε₀ + R⁻¹ := add_le_add h2 (inv_anti₀ hR0 h1)
    rw [h.point]
    calc _ ≤ C * (1 + ‖x + ζ.im • v‖)^N * (ζ.re + ζ.re⁻¹)^N := h.bound _ h4 _
      _ ≤ C * ((1 + R * ‖v‖) * (1 + ‖x‖))^N * (2*ε₀ + R⁻¹)^N := by
          have := h.nonneg
          gcongr
      _ = _ := by rw [mul_pow]; ring
  have hc := norm_deriv_le_of_forall_mem_sphere_norm_le hR0 (hd.diffContOnCl_ball hs) hb
  rw [(h.hasDerivAt x (ζ := (ε:ℂ)) (hs (Metric.mem_closedBall_self hR0.le))).deriv] at hc
  exact hc.trans_eq (by ring)

/-! ## The integrals at the distance `ε` -/

omit h in
/-- The integral of `f` against `W` at the distance `ε`. -/
def pairing (W : Z → ℂ) (z : X → Z) (u : Z) (ε : ℝ) (f : 𝓢(X,ℂ)) : ℂ := ∫ x, f x * W (z x + (ε:ℂ) • u) ∂μ

omit h in
/-- The operator on test functions that corresponds to the derivative in `ε`. -/
def move (v : X) : 𝓢(X,ℂ) →L[ℂ] 𝓢(X,ℂ) := I • LineDeriv.lineDerivOpCLM ℂ 𝓢(X,ℂ) v

omit h [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem move_apply (f : 𝓢(X,ℂ)) (x : X) : move v f x = I * fderiv ℝ f x v := rfl

theorem Approach.bound' {ε : ℝ} (hε : 0 < ε) (x : X) : ‖W (z x + (ε:ℂ) • u)‖ ≤ C * (ε + ε⁻¹)^N * (1 + ‖x‖)^N :=
  (h.bound ε hε x).trans_eq (by ring)

theorem Approach.const_nonneg {ε : ℝ} (hε : 0 < ε) : 0 ≤ C * (ε + ε⁻¹)^N := mul_nonneg h.nonneg (by positivity)

theorem Approach.integrable {ε : ℝ} (hε : 0 < ε) (f : 𝓢(X,ℂ)) : Integrable (fun x => f x * W (z x + (ε:ℂ) • u)) μ :=
  pair_integrable μ (h.const_nonneg hε) (h.continuous hε).aestronglyMeasurable (h.bound' hε) f

theorem Approach.pairing_sub {ε : ℝ} (hε : 0 < ε) (f g : 𝓢(X,ℂ)) :
    pairing μ W z u ε (f - g) = pairing μ W z u ε f - pairing μ W z u ε g := by
  rw [pairing, pairing, pairing, ← integral_sub (h.integrable μ hε f) (h.integrable μ hε g)]
  exact integral_congr_ae (Eventually.of_forall fun x => sub_mul (f x) (g x) _)

theorem Approach.pairing_bound {ε : ℝ} (hε : 0 < ε) (f : 𝓢(X,ℂ)) :
    ‖pairing μ W z u ε f‖ ≤ C * (ε + ε⁻¹)^N * massOf μ N * weight μ N f :=
  pair_norm μ (h.const_nonneg hε) (h.bound' hε) f

/-- The derivative with respect to `ε`, moved to the test function. -/
theorem Approach.hasDerivAt_pairing {ε₀ : ℝ} (h0 : 0 < ε₀) (f : 𝓢(X,ℂ)) :
    HasDerivAt (fun ε => pairing μ W z u ε f) (pairing μ W z u ε₀ (move v f)) ε₀ := by
  borelize Z
  obtain ⟨K,hK,hb⟩ := h.deriv_bound h0
  have hball : Metric.ball ε₀ (ε₀/2) ∈ 𝓝 ε₀ := Metric.ball_mem_nhds _ (by positivity)
  have hpos : ∀ ε ∈ Metric.ball ε₀ (ε₀/2), 0 < ε := fun ε hε => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hε; linarith [hε.1]
  have hmeas : AEStronglyMeasurable (fun x => fderiv ℂ W (z x + (ε₀:ℂ) • u) u) μ :=
    ((measurable_fderiv_apply_const ℂ W u).comp (h.cont.add continuous_const).measurable).aestronglyMeasurable
  have hb0 := hb ε₀ (Metric.mem_ball_self (by positivity))
  obtain ⟨hi,hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (𝕜 := ℝ) (x₀ := ε₀) hball
    (F := fun ε x => f x * W (z x + (ε:ℂ) • u)) (F' := fun ε x => f x * fderiv ℂ W (z x + (ε:ℂ) • u) u)
    (bound := fun x => K * (2^(N + μ.integrablePower) * weight μ N f) * (1 + ‖x‖)^(-(μ.integrablePower : ℝ)))
    (by filter_upwards [hball] with ε hε using (h.integrable μ (hpos ε hε) f).aestronglyMeasurable)
    (h.integrable μ h0 f) (f.continuous.aestronglyMeasurable.mul hmeas)
    (Eventually.of_forall fun x ε hε => pair_pointwise μ hK (hb ε hε) f x)
    ((Measure.integrable_pow_neg_integrablePower μ).const_mul _)
    (Eventually.of_forall fun x ε hε => (h.hasDerivAt_real x (hpos ε hε)).const_mul (f x))
  refine hd.congr_deriv ?_
  -- integration by parts in the direction `v`
  have h1 : Integrable (fun x => fderiv ℝ f x v * W (z x + (ε₀:ℂ) • u)) μ :=
    h.integrable μ h0 (LineDeriv.lineDerivOpCLM ℂ 𝓢(X,ℂ) v f)
  have h2 : Integrable (fun x => f x * (fderiv ℂ W (z x + (ε₀:ℂ) • u) u * I)) μ := by
    simpa only [mul_assoc] using hi.mul_const I
  have hp := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := μ) (B := ContinuousLinearMap.mul ℝ ℂ)
    (f := f) (f' := fun x => fderiv ℝ f x v) (g := fun x => W (z x + (ε₀:ℂ) • u))
    (g' := fun x => fderiv ℂ W (z x + (ε₀:ℂ) • u) u * I) (v := v) h1 h2 (h.integrable μ h0 f)
    (fun x _ => (f.hasFDerivAt x).hasLineDerivAt v) (fun x _ => h.hasLineDerivAt x h0)
  simp only [ContinuousLinearMap.mul_apply'] at hp
  have e1 : ∫ x, f x * (fderiv ℂ W (z x + (ε₀:ℂ) • u) u * I) ∂μ = (∫ x, f x * fderiv ℂ W (z x + (ε₀:ℂ) • u) u ∂μ) * I := by
    rw [← integral_mul_const]; simp only [mul_assoc]
  have e2 : pairing μ W z u ε₀ (move v f) = I * ∫ x, fderiv ℝ f x v * W (z x + (ε₀:ℂ) • u) ∂μ := by
    rw [pairing, ← integral_const_mul]; simp only [move_apply, mul_assoc]
  rw [e1] at hp
  rw [e2, ← neg_neg (∫ x, fderiv ℝ f x v * W (z x + (ε₀:ℂ) • u) ∂μ), ← hp]
  linear_combination (∫ x, f x * fderiv ℂ W (z x + (ε₀:ℂ) • u) u ∂μ) * I_mul_I

/-- **The uniform bound.** For `0 < ε ≤ 1` the integrals are bounded by a continuous function of `f` that vanishes at `0`. -/
theorem Approach.uniform : ∃ Q : 𝓢(X,ℂ) → ℝ, Continuous Q ∧ Q 0 = 0 ∧
    ∀ f, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ‖pairing μ W z u ε f‖ ≤ Q f := by
  have hA : 0 ≤ C * 2^N * massOf μ N := mul_nonneg (mul_nonneg h.nonneg (by positivity)) (massOf_nonneg μ N)
  refine ⟨fun f => ∑ n ∈ Finset.range (N+2), C * 2^N * massOf μ N * weight μ N ((move v)^[n] f), ?_, ?_, ?_⟩
  · exact continuous_finsetSum _ fun n _ =>
      continuous_const.mul ((continuous_weight μ N).comp ((move v).continuous.iterate n))
  · refine Finset.sum_eq_zero fun n _ => ?_
    rw [iterate_map_zero, map_zero, mul_zero]
  · intro f ε hε hε1
    have hd : ∀ n, ∀ t > 0, HasDerivAt (fun t => pairing μ W z u t ((move v)^[n] f))
        (pairing μ W z u t ((move v)^[n+1] f)) t := fun n t ht => by
      rw [Function.iterate_succ_apply']
      exact h.hasDerivAt_pairing μ ht _
    have hb : ∀ (g : 𝓢(X,ℂ)) (t : ℝ), 0 < t → t ≤ 1 →
        ‖pairing μ W z u t g‖ ≤ C * 2^N * massOf μ N * weight μ N g * (t⁻¹)^N := fun g t ht ht1 => by
      have h1 : t + t⁻¹ ≤ 2 * t⁻¹ := by linarith [ht1.trans ((one_le_inv₀ ht).2 ht1)]
      have h2 : (t + t⁻¹)^N ≤ 2^N * (t⁻¹)^N := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 N
      calc _ ≤ C * (t + t⁻¹)^N * massOf μ N * weight μ N g := h.pairing_bound μ ht g
        _ ≤ C * (2^N * (t⁻¹)^N) * massOf μ N * weight μ N g :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 h.nonneg)
              (massOf_nonneg μ N)) (apply_nonneg _ _)
        _ = _ := by ring
    have ht := taylor_bound (a := fun n t => pairing μ W z u t ((move v)^[n] f)) hd N
      (fun t ht ht1 => hb ((move v)^[N+1] f) t ht ht1) hε hε1
    have hs := Finset.sum_range_succ (fun n => C * 2^N * massOf μ N * weight μ N ((move v)^[n] f)) (N+1)
    refine ht.trans ((add_le_add (Finset.sum_le_sum fun n _ => ?_) le_rfl).trans hs.ge)
    simpa using hb ((move v)^[n] f) 1 one_pos le_rfl

end Approach
end
end TargetReconstruction.Boundary
