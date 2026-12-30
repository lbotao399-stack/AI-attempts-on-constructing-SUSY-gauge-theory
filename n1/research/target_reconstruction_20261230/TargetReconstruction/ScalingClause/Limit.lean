import TargetReconstruction.ScalingClause.Vectors
import TargetReconstruction.ScalingClause.Profile

/-! # The scaling limit

`dil s g` is `g` at the scale `s`. If `s ^ (-d) * W (dil s f) (dil s g)` has limits, then the limits vanish as soon as the vector of one test
function with integral one scales to zero (`limit_zero`). The logarithm gives such a function (`log_zero`). -/

namespace TargetReconstruction.Scaling
open Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

/-- `g` at the scale `s`. -/
def dil (s : ℝ) (g : Test) : Test := if h : s = 0 then 0 else
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.smulLeft (Units.mk0 s⁻¹ (inv_ne_zero h))) g

variable {s d : ℝ} {f g : Test}

theorem dil_eq (hs : 0 < s) (g : Test) (x : Space) : dil s g x = g (s⁻¹ • x) := by rw [dil, dif_neg hs.ne']; rfl
theorem dil_smul (hs : 0 < s) (g : Test) (x : Space) : dil s g (s • x) = g x := by rw [dil_eq hs, inv_smul_smul₀ hs.ne']
theorem cj_dil (hs : 0 < s) (g : Test) : cj (dil s g) = dil s (cj g) := by ext x; simp [dil_eq hs]

theorem der_dil (hs : 0 < s) (m : Space) (g : Test) : der m (dil s g) = ((s⁻¹ : ℝ) : ℂ) • dil s (der m g) := by
  ext x
  have h : HasFDerivAt (fun x : Space => s⁻¹ • x) (s⁻¹ • ContinuousLinearMap.id ℝ Space) x := (hasFDerivAt_id x).const_smul s⁻¹
  have h2 := (g.hasFDerivAt (s⁻¹ • x)).comp x h
  have h3 : (dil s g : Space → ℂ) = g ∘ fun x : Space => s⁻¹ • x := funext fun x => dil_eq hs g x
  rw [der_apply, h3, h2.fderiv]
  simp [dil_eq hs, der_apply]

theorem integral_dil {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (hs : 0 < s) (φ : Space → V) : ∫ x, φ (s⁻¹ • x) = s ^ 4 • ∫ x, φ x := by
  rw [Measure.integral_comp_inv_smul_of_nonneg _ _ hs.le]; simp

theorem tsupport_dil (hs : 0 < s) (g : Test) {x : Space} (hx : x ∈ tsupport (dil s g)) : s⁻¹ • x ∈ tsupport g := by
  have h3 : (dil s g : Space → ℂ) = g ∘ fun x : Space => s⁻¹ • x := funext fun x => dil_eq hs g x
  rw [h3] at hx
  exact tsupport_comp_subset_preimage (g : Space → ℂ) (by fun_prop : Continuous fun x : Space => s⁻¹ • x) hx

theorem compact_dil (hs : 0 < s) (hg : HasCompactSupport g) : HasCompactSupport (dil s g) := by
  have h3 : (dil s g : Space → ℂ) = g ∘ Homeomorph.smulOfNeZero s⁻¹ (inv_ne_zero hs.ne') := funext fun x => dil_eq hs g x
  rw [h3]; exact hg.comp_homeomorph _

/-! ## The vectors at small scale -/

section Vectors
variable {T : QuantumTheory} {Ω : T.domain}

/-- The size of the vector of `g` at the scale `s`. -/
def size (T : QuantumTheory) (Ω : T.domain) (d s : ℝ) (g : Test) : ℝ := s ^ (-(d / 2)) * ‖(vec T Ω (dil s g) : T.H)‖

theorem size_nonneg (hs : 0 < s) : 0 ≤ size T Ω d s g := by unfold size; positivity

theorem rpow_half (hs : 0 < s) (d : ℝ) : s ^ (-(d / 2)) * s ^ (-(d / 2)) = s ^ (-d) := by rw [← Real.rpow_add hs]; congr 1; ring

theorem norm_twoPoint_le (hW : IsWightman T) (hΩ : (Ω : T.H) = T.vacuum) (hs : 0 < s) (f g : Test) :
    ‖((s ^ (-d) : ℝ) : ℂ) * T.twoPoint Ω (dil s f) (dil s g)‖ ≤ size T Ω d s (cj f) * size T Ω d s g := by
  rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity), twoPoint_eq hW hΩ, cj_dil hs, ← rpow_half hs, size, size]
  refine (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by positivity)).trans_eq ?_
  ring

theorem size_sq (hW : IsWightman T) (hΩ : (Ω : T.H) = T.vacuum) (hs : 0 < s) (g : Test) :
    size T Ω d s g = Real.sqrt (((s ^ (-d) : ℝ) : ℂ) * T.twoPoint Ω (dil s (cj g)) (dil s g)).re := by
  have e : (((s ^ (-d) : ℝ) : ℂ) * T.twoPoint Ω (dil s (cj g)) (dil s g)).re = size T Ω d s g ^ 2 := by
    rw [twoPoint_eq hW hΩ, cj_dil hs, cj_cj, inner_self_eq_norm_sq_to_K, size, mul_pow, sq (s ^ _), rpow_half hs, re_ofReal_mul]
    congr 1
    norm_cast
  rw [e, Real.sqrt_sq (size_nonneg hs)]

/-- The bound of `norm_vec_le` at the scales `s` and `s * ε`. -/
theorem size_le (hW : IsWightman T) (hΩ : (Ω : T.H) = T.vacuum) (h : Test) (h1 : ∫ x, h x = 1) (g : Test) {ε : ℝ} (hε : 0 < ε) (hs : 0 < s) :
    size T Ω d s g ≤ (∫ x, ‖g x‖) * (ε ^ 4)⁻¹ * ε ^ (d / 2) * size T Ω d (s * ε) h +
      ε * ∑ μ, (∫ x : Space, ‖h x‖ * |x μ|) * size T Ω d s (der (EuclideanSpace.single μ 1) g) := by
  have ht : 0 < s * ε := mul_pos hs hε
  have k := norm_vec_le hW hΩ ((((s * ε) ^ 4)⁻¹ : ℝ) • dil (s * ε) h) (dil s g) (by
    simp only [smul_apply, dil_eq ht]
    rw [integral_smul, integral_dil ht, h1, smul_smul, inv_mul_cancel₀ (by positivity), one_smul])
  have e1 : ∫ x, ‖dil s g x‖ = s ^ 4 * ∫ x, ‖g x‖ := by simp only [dil_eq hs]; exact integral_dil hs fun x => ‖g x‖
  have e2 : ‖(vec T Ω ((((s * ε) ^ 4)⁻¹ : ℝ) • dil (s * ε) h) : T.H)‖ = ((s * ε) ^ 4)⁻¹ * ‖(vec T Ω (dil (s * ε) h) : T.H)‖ := by
    have : (((s * ε) ^ 4)⁻¹ : ℝ) • dil (s * ε) h = ((((s * ε) ^ 4)⁻¹ : ℝ) : ℂ) • dil (s * ε) h := by ext x; simp
    rw [this, vec_smul hW, Submodule.coe_smul, norm_smul, norm_real, Real.norm_of_nonneg (by positivity)]
  have e3 (μ : Fin 4) : ∫ x : Space, ‖((((s * ε) ^ 4)⁻¹ : ℝ) • dil (s * ε) h) x‖ * |x μ| = s * ε * ∫ x : Space, ‖h x‖ * |x μ| := by
    have : (fun x : Space => ‖((((s * ε) ^ 4)⁻¹ : ℝ) • dil (s * ε) h) x‖ * |x μ|) =
        fun x => ((s * ε) ^ 4)⁻¹ * (s * ε) * (‖h ((s * ε)⁻¹ • x)‖ * |((s * ε)⁻¹ • x) μ|) := by
      funext x
      simp only [smul_apply, dil_eq ht, norm_smul, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr ht)]
      rw [Real.norm_of_nonneg (by positivity)]
      field_simp
    rw [this, integral_const_mul, integral_dil ht fun x => ‖h x‖ * |x μ|, smul_eq_mul]
    field_simp
  have e4 (μ : Fin 4) : ‖(vec T Ω (der (EuclideanSpace.single μ 1) (dil s g)) : T.H)‖ = s⁻¹ * ‖(vec T Ω (dil s (der (EuclideanSpace.single μ 1) g)) : T.H)‖ := by
    rw [der_dil hs, vec_smul hW, Submodule.coe_smul, norm_smul, norm_real, Real.norm_of_nonneg (by positivity)]
  simp only [e1, e2, e3, e4] at k
  have q := mul_le_mul_of_nonneg_left k (Real.rpow_nonneg hs.le (-(d / 2)))
  refine q.trans_eq ?_
  have e5 : (s * ε) ^ (-(d / 2)) * ε ^ (d / 2) = s ^ (-(d / 2)) := by
    rw [Real.mul_rpow hs.le hε.le, mul_assoc, ← Real.rpow_add hε, neg_add_cancel, Real.rpow_zero, mul_one]
  simp only [size]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← e5]
  congr 1
  · field_simp
  · refine Finset.sum_congr rfl fun μ _ => ?_
    rw [e5]; field_simp

/-- If the vector of one test function with integral one scales to zero, all limits vanish. -/
theorem limit_zero (hW : IsWightman T) (hΩ : (Ω : T.H) = T.vacuum) {Λ : Test → Test → ℂ}
    (hΛ : ∀ f g, Tendsto (fun s : ℝ => ((s ^ (-d) : ℝ) : ℂ) * T.twoPoint Ω (dil s f) (dil s g)) (𝓝[>] 0) (𝓝 (Λ f g)))
    (h : Test) (h1 : ∫ x, h x = 1) (h0 : Λ (cj h) h = 0) (f g : Test) : Λ f g = 0 := by
  let ν : Test → ℝ := fun g => Real.sqrt (Λ (cj g) g).re
  have lν (g : Test) : Tendsto (fun s => size T Ω d s g) (𝓝[>] 0) (𝓝 (ν g)) := by
    refine Tendsto.congr' (eventually_mem_nhdsWithin.mono fun s hs => (size_sq hW hΩ hs g).symm) ?_
    exact (Real.continuous_sqrt.tendsto _).comp ((continuous_re.tendsto _).comp (hΛ (cj g) g))
  have ν0 : ν h = 0 := by simp [ν, h0]
  have z (g : Test) : ν g = 0 := by
    refine le_antisymm ?_ (Real.sqrt_nonneg _)
    set K := ∑ μ, (∫ x : Space, ‖h x‖ * |x μ|) * ν (der (EuclideanSpace.single μ 1) g)
    have b (ε : ℝ) (hε : 0 < ε) : ν g ≤ ε * K := by
      have t : Tendsto (fun s : ℝ => s * ε) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_mem_nhdsWithin.mono fun s hs => mul_pos hs hε⟩
        have : Tendsto (fun s : ℝ => s * ε) (𝓝 0) (𝓝 (0 * ε)) := (continuous_mul_const ε).tendsto 0
        rw [zero_mul] at this; exact this.mono_left nhdsWithin_le_nhds
      have r := (((lν h).comp t).const_mul ((∫ x, ‖g x‖) * (ε ^ 4)⁻¹ * ε ^ (d / 2))).add
        ((tendsto_finsetSum Finset.univ fun μ _ => (lν (der (EuclideanSpace.single μ 1) g)).const_mul (∫ x : Space, ‖h x‖ * |x μ|)).const_mul ε)
      rw [ν0, mul_zero, zero_add] at r
      exact le_of_tendsto_of_tendsto (lν g) r (eventually_mem_nhdsWithin.mono fun s hs => size_le hW hΩ h h1 g hε hs)
    have t : Tendsto (fun ε : ℝ => ε * K) (𝓝[>] 0) (𝓝 (0 * K)) := ((continuous_mul_const K).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [zero_mul] at t
    exact ge_of_tendsto t (eventually_mem_nhdsWithin.mono fun ε hε => b ε hε)
  have p := (lν (cj f)).mul (lν g)
  rw [z, z, mul_zero] at p
  exact tendsto_nhds_unique (hΛ f g) (squeeze_zero_norm' (eventually_mem_nhdsWithin.mono fun s hs => norm_twoPoint_le hW hΩ hs f g) p)

end Vectors

/-! ## The logarithm -/

theorem exists_plane (h : Separated f g) : ∃ c, (∀ x ∈ tsupport f, c < x 3) ∧ ∀ x ∈ tsupport g, x 3 < c := by
  obtain ⟨hf, hg, h⟩ := h
  rcases (tsupport f).eq_empty_or_nonempty with e | ne
  · obtain ⟨M, hM⟩ := (hg.isCompact.image (f := fun x : Space => x 3) (by fun_prop)).bddAbove
    exact ⟨M + 1, by simp [e], fun x hx => (hM (Set.mem_image_of_mem _ hx)).trans_lt (by linarith)⟩
  · obtain ⟨x₀, hx₀, m⟩ := hf.isCompact.exists_isMinOn ne (f := fun x : Space => x 3) (by fun_prop)
    rcases (tsupport g).eq_empty_or_nonempty with e' | ne'
    · exact ⟨x₀ 3 - 1, fun x hx => (sub_one_lt _).trans_le (m hx), by simp [e']⟩
    · obtain ⟨y₀, hy₀, m'⟩ := hg.isCompact.exists_isMaxOn ne' (f := fun x : Space => x 3) (by fun_prop)
      have := h x₀ hx₀ y₀ hy₀
      refine ⟨(x₀ 3 + y₀ 3) / 2, fun x hx => ?_, fun x hx => ?_⟩
      · have : x₀ 3 ≤ x 3 := m hx; linarith
      · have : x 3 ≤ y₀ 3 := m' hx; linarith

theorem exists_slides (p : 𝓢(ℝ, ℂ)) {c : ℝ} (hf : HasCompactSupport f) (hg : HasCompactSupport g) (h₀ : ∀ x ∈ tsupport f, c < x 3)
    (h₁ : ∀ x ∈ tsupport g, x 3 < c) : ∃ F G, IsSlide p c f F ∧ IsSlide p c g G := by
  obtain ⟨F, hF⟩ := exists_slide p (s := -1) (Or.inr rfl) f hf fun x hx => by have := h₀ x hx; linarith
  obtain ⟨G, hG⟩ := exists_slide p (s := 1) (Or.inl rfl) g hg fun x hx => by have := h₁ x hx; linarith
  exact ⟨F, G, hF, hG⟩

/-- `Pair.euclid` at the scale `s`. -/
theorem Pair.euclid_dil {W : Test → Test → ℂ} {C : (Fin 2 → Fin 4 → ℂ) → ℂ} {E : Test → Test → ℂ} (D : Pair W C)
    (hE : ∀ f g, Separated f g → E f g = ∫ y : Fin 2 → Space, f (y 0) * g (y 1) * C (euclidean y)) {p : 𝓢(ℝ, ℂ)} (P : Profile p) {c : ℝ}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) (h₀ : ∀ x ∈ tsupport f, c < x 3) (h₁ : ∀ x ∈ tsupport g, x 3 < c) {F G : Test}
    (hF : IsSlide p c f F) (hG : IsSlide p c g G) (hs : 0 < s) : E (dil s f) (dil s g) = W (dil s F) (dil s G) := by
  have hf' := compact_dil hs hf
  have hg' := compact_dil hs hg
  have a₀ : ∀ x ∈ tsupport (dil s f), s * c < x 3 := fun x hx => by
    have := h₀ _ (tsupport_dil hs f hx)
    rwa [PiLp.smul_apply, smul_eq_mul, inv_mul_eq_div, lt_div_iff₀ hs, mul_comm] at this
  have a₁ : ∀ x ∈ tsupport (dil s g), x 3 < s * c := fun x hx => by
    have := h₁ _ (tsupport_dil hs g hx)
    rwa [PiLp.smul_apply, smul_eq_mul, inv_mul_eq_div, div_lt_iff₀ hs, mul_comm] at this
  obtain ⟨F', G', hF', hG'⟩ := exists_slides p hf' hg' a₀ a₁
  rw [hE _ _ ⟨hf', hg', fun x hx y hy => (a₁ y hy).trans (a₀ x hx)⟩]
  exact D.euclid P hf' hg' a₀ a₁ (hF.dilate hs (dil_smul hs f) (dil_smul hs F) hF'.integrable) (hG.dilate hs (dil_smul hs g) (dil_smul hs G) hG'.integrable)

theorem tendsto_rpow_log {a : ℝ} (ha : 0 < a) : Tendsto (fun r : ℝ => r ^ a * Real.log r ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_log_mul_rpow_nhdsGT_zero (half_pos ha)).pow 2
  rw [zero_pow two_ne_zero] at h
  refine h.congr' (eventually_mem_nhdsWithin.mono fun r hr => ?_)
  rw [mul_pow, ← Real.rpow_natCast (r ^ (a / 2)), ← Real.rpow_mul (le_of_lt hr)]
  push_cast
  rw [div_mul_cancel₀ a two_ne_zero, mul_comm]

theorem tendsto_rpow_div_log {a : ℝ} (ha : 0 ≤ a) : Tendsto (fun r : ℝ => r ^ a * (Real.log r ^ 2)⁻¹) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun r : ℝ => (Real.log r ^ 2)⁻¹) (𝓝[>] 0) (𝓝 0) := by
    have := (tendsto_pow_atTop two_ne_zero).comp (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
    exact (tendsto_inv_atTop_zero.comp this).congr fun r => by simp
  refine squeeze_zero' (eventually_mem_nhdsWithin.mono fun r hr => ?_) ?_ h
  · have : (0 : ℝ) < r := hr
    positivity
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)] with r (hr : 0 < r) (h1 : r < 1)
    exact mul_le_of_le_one_left (by positivity) (Real.rpow_le_one hr.le h1.le ha)

/-- With a logarithmic short-distance limit, the limits with a power vanish on the slides of separated functions. -/
theorem log_zero {W E Λ Λ' : Test → Test → ℂ} {C : (Fin 2 → Fin 4 → ℂ) → ℂ} (D : Pair W C)
    (hE : ∀ f g, Separated f g → E f g = ∫ y : Fin 2 → Space, f (y 0) * g (y 1) * C (euclidean y)) {p : 𝓢(ℝ, ℂ)} (P : Profile p)
    (hΛ : ∀ f g, Tendsto (fun s : ℝ => ((s ^ (-d) : ℝ) : ℂ) * W (dil s f) (dil s g)) (𝓝[>] 0) (𝓝 (Λ f g))) {r : ℕ → ℝ} (r0 : ∀ n, 0 < r n)
    (hr : Tendsto r atTop (𝓝 0)) (hne : ∃ f g, Separated f g ∧ Λ' f g ≠ 0)
    (hΛ' : ∀ f g, Separated f g → Tendsto (fun n => (((r n)⁻¹ ^ 2 * Real.log (r n) ^ 2 : ℝ) : ℂ) * E (dil (r n) f) (dil (r n) g)) atTop (𝓝 (Λ' f g)))
    {c : ℝ} (hf : HasCompactSupport f) (hg : HasCompactSupport g) (h₀ : ∀ x ∈ tsupport f, c < x 3) (h₁ : ∀ x ∈ tsupport g, x 3 < c) {F G : Test}
    (hF : IsSlide p c f F) (hG : IsSlide p c g G) : Λ F G = 0 := by
  have hr' : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hr, Eventually.of_forall r0⟩
  rcases le_or_gt d 2 with hd | hd
  · have a := (hΛ F G).comp hr'
    have b := hΛ' f g ⟨hf, hg, fun x hx y hy => (h₁ y hy).trans (h₀ x hx)⟩
    have k := (((continuous_ofReal.tendsto _).comp (tendsto_rpow_div_log (sub_nonneg.mpr hd))).comp hr').mul b
    rw [ofReal_zero, zero_mul] at k
    refine tendsto_nhds_unique a (k.congr' ?_)
    filter_upwards [hr.eventually (Iio_mem_nhds one_pos)] with n (h1 : r n < 1)
    simp only [Function.comp_apply]
    rw [D.euclid_dil hE P hf hg h₀ h₁ hF hG (r0 n), ← mul_assoc, ← ofReal_mul]
    congr 2
    have l : Real.log (r n) ≠ 0 := (Real.log_neg (r0 n) h1).ne
    rw [show -d = (2 - d) - (2 : ℕ) by push_cast; ring, Real.rpow_sub (r0 n) (2 - d), Real.rpow_natCast]
    field_simp
  · exfalso
    obtain ⟨f, g, hs, hne⟩ := hne
    obtain ⟨c, h₀, h₁⟩ := exists_plane hs
    obtain ⟨F, G, hF, hG⟩ := exists_slides p hs.1 hs.2.1 h₀ h₁
    refine hne (tendsto_nhds_unique (hΛ' f g hs) ?_)
    have k := (((continuous_ofReal.tendsto _).comp (tendsto_rpow_log (sub_pos.mpr hd))).comp hr').mul ((hΛ F G).comp hr')
    rw [ofReal_zero, zero_mul] at k
    refine k.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [D.euclid_dil hE P hs.1 hs.2.1 h₀ h₁ hF hG (r0 n), ← mul_assoc, ← ofReal_mul]
    congr 2
    rw [show -d = -(d - 2) - (2 : ℕ) by push_cast; ring, Real.rpow_sub (r0 n) (-(d - 2)), Real.rpow_natCast, Real.rpow_neg (r0 n).le]
    have := (Real.rpow_pos_of_pos (r0 n) (d - 2)).ne'
    have := (r0 n).ne'
    field_simp

/-! ## A test function whose slide is symmetric -/

/-- The reflection of time. -/
def flip : Space ≃L[ℝ] Space :=
  let R : Space →L[ℝ] Space := ContinuousLinearMap.id ℝ Space - (2 : ℝ) • (EuclideanSpace.proj (3 : Fin 4) : Space →L[ℝ] ℝ).smulRight e
  have h (x : Space) : R (R x) = x := by
    ext i; by_cases h : i = 3
    · subst h; simp [R]; ring
    · simp [R, e_of_ne h]
  ContinuousLinearEquiv.equivOfInverse R R h h

theorem flip_apply (x : Space) : flip x = put x (-(x 3)) := by
  ext i; by_cases h : i = 3
  · subst h; simp [flip]; ring
  · simp [flip, put_of_ne, e_of_ne h, h]

/-- A pair of separated functions whose slides are conjugate to each other and have integral one. -/
theorem exists_symmetric {p : 𝓢(ℝ, ℂ)} (P : Profile p) : ∃ f g G : Test, HasCompactSupport f ∧ HasCompactSupport g ∧ (∀ x ∈ tsupport f, 0 < x 3) ∧
    (∀ x ∈ tsupport g, x 3 < 0) ∧ IsSlide p 0 f (cj G) ∧ IsSlide p 0 g G ∧ ∫ x, G x = 1 := by
  obtain ⟨u, hu, u1⟩ := exists_unit
  obtain ⟨M, hM⟩ := (hu.isCompact.image (f := fun x : Space => x 3) (by fun_prop)).bddAbove
  let g : Test := tr (-(M + 1) • e) u
  have hg : HasCompactSupport g := compact_tr hu _
  have g3 : ∀ x ∈ tsupport g, x 3 < 0 := fun x hx => by
    have h1 : x - (-(M + 1) • e) ∈ tsupport u := tsupport_comp_subset_preimage (u : Space → ℂ) (by fun_prop : Continuous fun x : Space => x - (-(M + 1) • e)) hx
    have h2 := hM (Set.mem_image_of_mem _ h1)
    simp at h2; linarith
  let f : Test := cj (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ flip g)
  have fe (x : Space) : f x = conj (g (put x (-(x 3)))) := by rw [← flip_apply]; rfl
  have sf : ∀ x ∈ tsupport f, flip x ∈ tsupport g := by
    have hc : IsClosed (flip ⁻¹' tsupport g) := (isClosed_tsupport g).preimage flip.continuous
    refine fun x hx => closure_minimal (fun x hx => ?_) hc hx
    refine subset_tsupport _ fun h => hx ?_
    rw [fe, ← flip_apply, h, map_zero]
  have hf : HasCompactSupport f := HasCompactSupport.intro (flip.toHomeomorph.isCompact_preimage.mpr hg.isCompact) fun x hx => by
    by_contra h; exact hx (sf x (subset_tsupport _ h))
  have f3 : ∀ x ∈ tsupport f, 0 < x 3 := fun x hx => by have := g3 _ (sf x hx); rw [flip_apply, put_three] at this; linarith
  obtain ⟨F, G, hF, hG⟩ := exists_slides p hf hg f3 g3
  have k : F = cj G := by
    ext x
    rw [cj_apply, hF.eq, hG.eq, ← integral_conj, ← integral_neg_eq_self]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    simp only [kern, fe, put_put, put_three, neg_neg, zero_sub, map_mul, conj_ofReal, abs_neg, ← P.symm]
    congr 3
    rw [inv_neg, neg_mul, neg_neg]
  refine ⟨f, g, G, hf, hg, f3, g3, k ▸ hF, hG, ?_⟩
  have i := hG.integral_mul' (Φ := fun _ => 1) (M := 1) (fun x hx => by have := g3 x hx; linarith) continuous_const (by simp)
  simp only [mul_one, P.integral] at i
  rw [i, ← u1]
  exact integral_sub_right_eq_self (u : Space → ℂ) _

end
end TargetReconstruction.Scaling
