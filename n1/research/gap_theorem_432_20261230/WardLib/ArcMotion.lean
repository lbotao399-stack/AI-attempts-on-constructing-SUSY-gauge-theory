import WardDag.AngularFinite
import WardLib.ArcSpan
import WardLib.Pairs
import WardLib.Radial

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

/-! From the integrated equation of motion along spatial curves to the derivative along every great circle of
directions. Used by N7. -/

namespace GoT.WardProof.ArcMotion

open Theory Spread Pairs ArcSpan

variable {T : Theory} {N M : ℕ} (S : T.ShortDistance N M)

/-- `lam · c + ℓ(D)` -/
def ob (lam : ℂ) (ℓ : T.L →ₗ[ℂ] ℂ) (V W : T.L) (x y : E4) : ℂ := lam * S.c x y V W + ℓ (S.D x y V W)

/-- The integrated equation of motion for `lam · c + ℓ(D)`. -/
def Moves (lam : ℂ) (ℓ : T.L →ₗ[ℂ] ℂ) (V W : T.L) : Prop :=
  ∃ C δ r : ℝ, 0 < δ ∧ 0 < r ∧ ∀ x y : ℝ → E4, ContDiff ℝ 1 x → ContDiff ℝ 1 y →
    (∀ t, x t 0 = 0 ∧ y t 0 = 0) → ∀ ρ : ℝ,
    (∀ t ∈ Set.Icc (0 : ℝ) 1, (x t, y t) ∈ Theory.Shape (1 / 2) r ∧ dist (x t) (y t) ≤ ρ ∧
      ‖deriv x t‖ ≤ 1 ∧ ‖deriv y t‖ ≤ 1) →
    ‖ob S lam ℓ V W (x 1) (y 1) - ob S lam ℓ V W (x 0) (y 0) -
      ∫ t in (0 : ℝ)..1, ∑ μ, ((deriv x t μ : ℂ) * ob S lam ℓ (T.der μ V) W (x t) (y t) +
        (deriv y t μ : ℂ) * ob S lam ℓ V (T.der μ W) (x t) (y t))‖ ≤ C * ρ ^ δ

def dar (t : ℝ) : E4 := -Real.sin t • e₁' + Real.cos t • e₂

theorem ar_norm (t : ℝ) : ‖arc e₁' e₂ t‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
  simp [arc, e₁', e₂]

theorem dar_norm (t : ℝ) : ‖dar t‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
  simp [dar, e₁', e₂]

theorem ar_zero (t : ℝ) : arc e₁' e₂ t 0 = 0 := by simp [arc, e₁', e₂]

theorem ar_deriv (t : ℝ) : HasDerivAt (arc e₁' e₂) (dar t) t :=
  ((Real.hasDerivAt_cos t).smul_const _).add ((Real.hasDerivAt_sin t).smul_const _)

theorem ar_smooth : ContDiff ℝ 1 (arc e₁' e₂) :=
  (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

theorem ar_at0 : arc e₁' e₂ 0 = e₁' := by simp [arc]

/-- the observable along the great circle -/
def g (lam : ℂ) (ℓ : T.L →ₗ[ℂ] ℂ) (V W : T.L) (s t : ℝ) : ℂ :=
  lam * S.cAt V W s (arc e₁' e₂ t) + ℓ (S.dAt V W s (arc e₁' e₂ t))

/-- its velocity -/
def F (lam : ℂ) (ℓ : T.L →ₗ[ℂ] ℂ) (V W : T.L) (s t : ℝ) : ℂ :=
  ∑ μ, ((s / 2 : ℝ) : ℂ) * ((dar t μ : ℂ) * (g S lam ℓ (T.der μ V) W s t - g S lam ℓ V (T.der μ W) s t))

variable {S}

theorem step {lam : ℂ} {ℓ : T.L →ₗ[ℂ] ℂ} {V W : T.L} (H : Moves S lam ℓ V W) :
    ∃ C δ r : ℝ, 0 < δ ∧ 0 < r ∧ ∀ s, 0 < s → s ≤ r → ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ‖g S lam ℓ V W s τ - g S lam ℓ V W s 0 - ∫ t in (0 : ℝ)..τ, F S lam ℓ V W s t‖ ≤ C * s ^ δ := by
  obtain ⟨C, δ, r, d0, r0, H⟩ := H
  refine ⟨C, δ, min r 2, d0, lt_min r0 two_pos, fun s s0 sr τ hτ => ?_⟩
  let x : ℝ → E4 := fun u => (s / 2) • arc e₁' e₂ (τ * u)
  have dx (u : ℝ) : HasDerivAt x ((s / 2) • τ • dar (τ * u)) u := by
    have := (ar_deriv (τ * u)).scomp u ((hasDerivAt_id u).const_mul τ)
    rw [mul_one] at this
    exact this.const_smul (s / 2)
  have cx : ContDiff ℝ 1 x := (ar_smooth.comp (contDiff_const.mul contDiff_id)).const_smul _
  have dy (u : ℝ) : HasDerivAt (fun u => -x u) (-((s / 2) • τ • dar (τ * u))) u := (dx u).neg
  have nd (u : ℝ) : ‖(s / 2) • τ • dar (τ * u)‖ ≤ 1 := by
    rw [norm_smul, norm_smul, dar_norm, mul_one, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hτ.1]
    have := sr.trans (min_le_right _ _)
    exact mul_le_one₀ (by linarith) hτ.1 hτ.2
  have k := H x (fun u => -x u) cx cx.neg (fun t => by simp [x, ar_zero]) s fun t _ => by
    obtain ⟨a, b⟩ := Radial.shape (ar_norm (τ * t)) r s0 (sr.trans (min_le_left _ _))
    refine ⟨a, b.le, ?_, ?_⟩
    · rw [(dx t).deriv]; exact nd t
    · rw [(dy t).deriv, norm_neg]; exact nd t
  have e : ∫ t in (0 : ℝ)..τ, F S lam ℓ V W s t =
      ∫ t in (0 : ℝ)..1, ∑ μ, ((deriv x t μ : ℂ) * ob S lam ℓ (T.der μ V) W (x t) (-x t) +
        (deriv (fun u => -x u) t μ : ℂ) * ob S lam ℓ V (T.der μ W) (x t) (-x t)) := by
    have c := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (F S lam ℓ V W s) τ
    rw [mul_zero, mul_one] at c
    rw [← c, ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [F, Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [(dx t).deriv, (dy t).deriv]
    change (τ : ℝ) • (_ * (_ * ((ob S lam ℓ (T.der μ V) W (x t) (-x t)) - ob S lam ℓ V (T.der μ W) (x t) (-x t)))) = _
    simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, Complex.real_smul]
    push_cast; ring
  rw [e]
  have x1 : x 1 = (s / 2) • arc e₁' e₂ τ := by simp only [x, mul_one]
  have x0 : x 0 = (s / 2) • arc e₁' e₂ 0 := by simp only [x, mul_zero]
  simp only [x0, x1] at k
  exact k

theorem fin1 (AF : Ward.AngularFinite) (h : Core T) {V W : T.L} (hV : V ∈ T.dim N) (hW : W ∈ T.dim M) :
    ∃ X : Submodule ℂ (ℝ → ℂ), FiniteDimensional ℂ X ∧ X ≤ Dif ∧ ∀ s, 0 < s → s ≤ S.r₀ (1 / 2) → ∀ lam ℓ,
      g S lam ℓ V W s ∈ X := by
  obtain ⟨K, p, a, Z, H, -⟩ := AF T h N M S V hV W hW
  let q : Fin K → ℝ → ℂ := fun k t => (p k).eval fun μ => (arc e₁' e₂ t μ : ℂ)
  refine ⟨Submodule.span ℂ (Set.range q), FiniteDimensional.span_of_finite ℂ (Set.finite_range q),
    Submodule.span_le.mpr ?_, fun s s0 s1 lam ℓ => ?_⟩
  · rintro _ ⟨k, rfl⟩; exact poly_dif _ _ _
  · have : g S lam ℓ V W s = ∑ k, (lam * a k s + ℓ (Z k s)) • q k := by
      funext t
      obtain ⟨e, e'⟩ := H s s0 s1 _ (ar_norm t)
      rw [g, e, e', map_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, q]; ring
    rw [this]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- One finite-dimensional space for all labels of bounded dimension. -/
theorem fin2 (AF : Ward.AngularFinite) (h : Core T) :
    ∃ X : Submodule ℂ (ℝ → ℂ), FiniteDimensional ℂ X ∧ X ≤ Dif ∧ ∀ V ∈ T.dim N, ∀ W ∈ T.dim M,
      ∀ s, 0 < s → s ≤ S.r₀ (1 / 2) → ∀ lam ℓ, g S lam ℓ V W s ∈ X := by
  obtain ⟨d, e, f, me, xe⟩ := Pole.coords h N
  obtain ⟨d', e', f', me', xe'⟩ := Pole.coords h M
  choose X fX dX hX using fun i : Fin d × Fin d' => fin1 (S := S) AF h (me i.1) (me' i.2)
  refine ⟨⨆ i, X i, inferInstance, iSup_le dX, fun V hV W hW s s0 s1 lam ℓ => ?_⟩
  have : g S lam ℓ V W s = ∑ i, ∑ j, (f i V * f' j W) • g S lam ℓ (e i) (e' j) s := by
    funext t
    let B : T.L →ₗ[ℂ] T.L →ₗ[ℂ] ℂ := lam • S.c ((s / 2) • arc e₁' e₂ t) (-((s / 2) • arc e₁' e₂ t)) +
      (S.D ((s / 2) • arc e₁' e₂ t) (-((s / 2) • arc e₁' e₂ t))).compr₂ ℓ
    have b (V W) : g S lam ℓ V W s t = B V W := by simp [g, B, ShortDistance.cAt, ShortDistance.dAt]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, b]
    exact bilin xe xe' B hV hW
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
    (Submodule.mem_iSup_of_mem (i, j) (hX (i, j) s s0 s1 lam ℓ))

def mulBy (φ : ℝ → ℂ) : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ) where
  toFun f := φ * f
  map_add' f f' := mul_add _ _ _
  map_smul' c f := by funext t; simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem fin3 (AF : Ward.AngularFinite) (h : Core T) {n m : ℕ} (hn : n + 2 ≤ N) (hm : m + 2 ≤ M) :
    ∃ Y : Submodule ℂ (ℝ → ℂ), FiniteDimensional ℂ Y ∧ Y ≤ Dif ∧ ∀ V ∈ T.dim n, ∀ W ∈ T.dim m,
      ∀ s, 0 < s → s ≤ S.r₀ (1 / 2) → ∀ lam ℓ, F S lam ℓ V W s ∈ Y := by
  obtain ⟨X, fX, dX, hX⟩ := fin2 (S := S) AF h
  let φ : Fin 4 → ℝ → ℂ := fun μ t => (dar t μ : ℂ)
  have dφ (μ) : Differentiable ℝ (φ μ) := by
    simp only [φ, dar, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact Complex.ofRealCLM.differentiable.comp
      ((Real.differentiable_sin.neg.mul_const _).add (Real.differentiable_cos.mul_const _))
  refine ⟨⨆ μ, X.map (mulBy (φ μ)), inferInstance, iSup_le fun μ => ?_, fun V hV W hW s s0 s1 lam ℓ => ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact (dφ μ).mul (dX hf)
  · have : F S lam ℓ V W s = ∑ μ, ((s / 2 : ℝ) : ℂ) •
        mulBy (φ μ) (g S lam ℓ (T.der μ V) W s - g S lam ℓ V (T.der μ W) s) := by
      funext t; simp [F, mulBy, φ, Finset.sum_apply]
    rw [this]
    refine Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem μ ⟨_, ?_, rfl⟩)
    exact sub_mem (hX _ (h.dim_mono hn (h.der_dim μ n V hV)) _ (h.dim_mono (by omega) hW) s s0 s1 lam ℓ)
      (hX _ (h.dim_mono (by omega) hV) _ (h.dim_mono hm (h.der_dim μ m W hW)) s s0 s1 lam ℓ)

theorem F_zero (lam : ℂ) (ℓ : T.L →ₗ[ℂ] ℂ) (V W : T.L) (s : ℝ) : F S lam ℓ V W s 0 =
    ((s / 2 : ℝ) : ℂ) * (g S lam ℓ (T.der 2 V) W s 0 - g S lam ℓ V (T.der 2 W) s 0) := by
  simp [F, dar, Fin.sum_univ_four, e₁', e₂]

/-- The derivative at the start of the circle. -/
theorem start (AF : Ward.AngularFinite) (h : Core T) {n m : ℕ} (hn : n + 2 ≤ N) (hm : m + 2 ≤ M) {V W : T.L}
    (hV : V ∈ T.dim n) (hW : W ∈ T.dim m) {lam : ℂ} {ℓ : T.L →ₗ[ℂ] ℂ} (H : Moves S lam ℓ V W) :
    Pow fun s => deriv (g S lam ℓ V W s) 0 - F S lam ℓ V W s 0 := by
  obtain ⟨X, fX, dX, hX⟩ := fin2 (S := S) AF h
  obtain ⟨Y, fY, dY, hY⟩ := fin3 (S := S) AF h hn hm
  obtain ⟨A, hA⟩ := deriv_bound dX dY
  obtain ⟨C, δ, r, d0, r0, hC⟩ := step H
  refine ⟨A * C, δ, min r (S.r₀ (1 / 2)), d0, lt_min r0 (S.r₀_pos _), fun s s0 sr => ?_⟩
  have s1 := sr.trans (min_le_right _ _)
  rw [mul_assoc]
  exact hA _ (hX V (h.dim_mono (by omega) hV) W (h.dim_mono (by omega) hW) s s0 s1 lam ℓ) _
    (hY V hV W hW s s0 s1 lam ℓ) _ (hC s s0 (sr.trans (min_le_left _ _)))

end GoT.WardProof.ArcMotion
