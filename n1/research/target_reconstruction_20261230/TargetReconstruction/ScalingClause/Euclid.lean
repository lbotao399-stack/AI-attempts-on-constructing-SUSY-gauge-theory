import TargetReconstruction.ScalingClause.Slide
import TargetReconstruction.ScalingClause.Continue

/-! # The Euclidean two-point function of separated functions

`Pair.euclid`: for `f` above and `g` below the time `c` the continuation at the Euclidean points, integrated against `f` and `g`, is the two-point
function of the slides of `f` and `g` to the time `c`. -/

namespace TargetReconstruction.Scaling
open Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap
noncomputable section

variable {W : Test → Test → ℂ} {C : (Fin 2 → Fin 4 → ℂ) → ℂ} {p : 𝓢(ℝ, ℂ)} {c : ℝ} {f g F G κ₀ κ₁ : Test}

/-- `IsSlide.integral_mul` in the variable of the profile. -/
theorem IsSlide.integral_mul' (h : IsSlide p c g G) (hc : ∀ x ∈ tsupport g, c - x 3 ≠ 0) {Φ : Space → ℂ} (hΦ : Continuous Φ) {M : ℝ}
    (hb : ∀ x, ‖Φ x‖ ≤ M) : ∫ b, G b * Φ b = ∫ y : Space, g y * ∫ r : ℝ, p r * Φ (put y ((c - y 3) * r)) := by
  rw [h.integral_mul hΦ hb]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  by_cases hy : y ∈ tsupport g
  · congr 1
    have h0 := hc y hy
    have := Measure.integral_comp_mul_left (fun t => ((|c - y 3|⁻¹ : ℝ) * p ((c - y 3)⁻¹ * t)) * Φ (put y t)) (c - y 3)
    have h1 : (|(c - y 3)⁻¹| : ℝ) ≠ 0 := abs_ne_zero.mpr (inv_ne_zero h0)
    refine smul_right_injective ℂ h1 ?_
    simp only
    rw [← this, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    simp only [inv_mul_cancel_left₀ h0, abs_inv, real_smul]; ring
  · simp [image_eq_zero_of_notMem_tsupport hy]

theorem integral_conv {u v φ : ℝ → ℂ} {M : ℝ} (hu : Integrable u) (hv : Integrable v) (hφ : Continuous φ) (hb : ∀ t, ‖φ t‖ ≤ M) :
    ∫ t, (∫ τ, u τ * v (t - τ)) * φ t = ∫ τ, u τ * ∫ t, v t * φ (t + τ) := by
  have i1 : Integrable fun q : ℝ × ℝ => u q.2 * v (q.1 - q.2) := hu.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hv
  have i2 : Integrable (Function.uncurry fun t τ : ℝ => u τ * v (t - τ) * φ t) :=
    i1.mul_bdd (c := M) (hφ.comp continuous_fst).aestronglyMeasurable (Eventually.of_forall fun q => hb _)
  simp only [← integral_mul_const]
  rw [integral_integral_swap i2]
  refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
  simp only
  rw [← integral_const_mul, ← integral_add_right_eq_self _ τ]
  exact integral_congr_ae (Eventually.of_forall fun t => by simp only [add_sub_cancel_right, mul_assoc])

/-- Two dampings compose. -/
theorem Profile.semigroup (P : Profile p) {θ : ℝ → ℂ} {M : ℝ} (hc : Continuous θ) (hb : ∀ t, ‖θ t‖ ≤ M)
    (hE : ∀ q : ℝ → ℂ, Continuous q → Integrable q → (∀ s : ℝ, 0 ≤ s → ∫ t : ℝ, exp (I * (s * t)) * q t = 0) → ∫ t, q t * θ t = 0)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ ρ, p ρ * ∫ r, p r * θ (β * r + α * ρ) = ∫ r, p r * θ ((α + β) * r) := by
  have iα := integrable_scaled p 0 hα
  have iβ := integrable_scaled p 0 hβ
  have iγ := integrable_scaled p 0 (add_pos hα hβ)
  let k : ℝ → ℂ := fun t => ∫ τ, scaled p 0 α τ * scaled p 0 β (t - τ)
  have ik : Integrable k := iα.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) iβ
  have ck : Continuous k := by
    refine continuous_of_dominated (bound := fun τ => ‖scaled p 0 α τ‖ * (‖((β⁻¹ : ℝ) : ℂ)‖ * sn 0 p))
      (fun t => ((continuous_scaled p 0 α).mul ((continuous_scaled p 0 β).comp (by fun_prop))).aestronglyMeasurable)
      (fun t => Eventually.of_forall fun τ => ?_) (iα.norm.mul_const _)
      (Eventually.of_forall fun τ => continuous_const.mul ((continuous_scaled p 0 β).comp (by fun_prop)))
    rw [norm_mul]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [scaled, norm_mul]; exact mul_le_mul_of_nonneg_left (norm_le_sn 0 p _) (norm_nonneg _)
  have ne (s t : ℝ) : ‖exp (I * (s * t))‖ ≤ 1 := by
    rw [show I * ((s : ℂ) * t) = ((s * t : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
  have h0 := hE (fun t => k t - scaled p 0 (α + β) t) (ck.sub (continuous_scaled _ _ _)) (ik.sub iγ) fun s hs => by
    have b {q : ℝ → ℂ} (hq : Integrable q) : Integrable fun t : ℝ => exp (I * (s * t)) * q t :=
      hq.bdd_mul (c := 1) (by fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun t => ne s t)
    simp only [mul_sub]
    rw [integral_sub (b ik) (b iγ), sub_eq_zero]
    have h1 := integral_conv iα iβ (φ := fun t : ℝ => exp (I * (s * t))) (by fun_prop) (ne s)
    have h2 (τ : ℝ) : ∫ t : ℝ, scaled p 0 β t * exp (I * (s * (t + τ : ℝ))) = exp (I * (s * τ)) * exp (-(I * ((0 : ℝ) - β * I) * s)) := by
      rw [← P.scaled_transform 0 hβ s hs, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only
      rw [show I * ((s : ℂ) * (t + τ : ℝ)) = I * (s * τ) + I * (s * t) by push_cast; ring, exp_add]; ring
    have h3 := P.scaled_transform 0 hα s hs
    calc ∫ t : ℝ, exp (I * (s * t)) * k t = ∫ t, k t * exp (I * (s * t)) := by simp only [mul_comm]
      _ = ∫ τ : ℝ, (exp (I * (s * τ)) * scaled p 0 α τ) * exp (-(I * ((0 : ℝ) - β * I) * s)) := by
        rw [h1]; simp only [h2]; exact integral_congr_ae (Eventually.of_forall fun τ => by simp only; ring)
      _ = _ := by
        rw [integral_mul_const, h3, P.scaled_transform 0 (add_pos hα hβ) s hs, ← exp_add]; congr 1; push_cast; ring
  have iθ {q : ℝ → ℂ} (hq : Integrable q) : Integrable fun t => q t * θ t := hq.mul_bdd (c := M) hc.aestronglyMeasurable (Eventually.of_forall hb)
  simp only [sub_mul] at h0
  rw [integral_sub (iθ ik) (iθ iγ), sub_eq_zero, integral_conv iα iβ hc hb, integral_scaled p 0 (add_pos hα hβ), integral_scaled p 0 hα] at h0
  simp only [sub_zero] at h0
  rw [← h0]
  refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
  simp only
  rw [integral_scaled p 0 hβ fun t => θ (t + α * ρ)]
  simp only [sub_zero]

/-- The smeared two-point function of the slides, in terms of `f` and `g`. -/
theorem Pair.expand (D : Pair W C) (P : Profile p) (h₀ : ∀ x ∈ tsupport f, c < x 3) (h₁ : ∀ x ∈ tsupport g, x 3 < c)
    (hF : IsSlide p c f F) (hG : IsSlide p c g G) (k₀ : HasCompactSupport κ₀) (k₁ : HasCompactSupport κ₁) :
    ∫ a, F a * ∫ b, G b * W κ₀ (tr (b - a) κ₁) =
      ∫ x, f x * ∫ y, g y * smear C (tr (put x 0) κ₀) (tr (put y 0) κ₁) ![-(x 3 * I), -(y 3 * I)] := by
  obtain ⟨M, hM⟩ := D.bounded κ₀ κ₁
  have cΘ := D.continuous κ₀ κ₁
  let Θ : Space → ℂ := fun v => W κ₀ (tr v κ₁)
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have e1 (a : Space) : ∫ b, G b * W κ₀ (tr (b - a) κ₁) = ∫ y : Space, g y * ∫ r : ℝ, p r * Θ (put y ((c - y 3) * r) - a) :=
    hG.integral_mul' (fun x hx => (sub_pos.mpr (h₁ x hx)).ne') (cΘ.comp (by fun_prop)) (fun x => hM _)
  have cΦ : Continuous fun a => ∫ b, G b * Θ (b - a) := by
    refine continuous_of_dominated (bound := fun b => ‖G b‖ * M) (fun a => (G.continuous.mul (cΘ.comp (by fun_prop))).aestronglyMeasurable)
      (fun a => Eventually.of_forall fun b => ?_) (G.integrable.norm.mul_const M)
      (Eventually.of_forall fun b => continuous_const.mul (cΘ.comp (by fun_prop)))
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
  have bΦ (a : Space) : ‖∫ b, G b * Θ (b - a)‖ ≤ (∫ b, ‖G b‖) * M := by
    rw [← integral_mul_const]
    exact norm_integral_le_of_norm_le (G.integrable.norm.mul_const M) (Eventually.of_forall fun b => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _))
  rw [show (∫ a, F a * ∫ b, G b * W κ₀ (tr (b - a) κ₁)) = _ from hF.integral_mul' (fun x hx => (sub_neg.mpr (h₀ x hx)).ne) cΦ bΦ]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [e1]
  by_cases hx : x ∈ tsupport f
  swap
  · simp [image_eq_zero_of_notMem_tsupport hx]
  congr 1
  let Ξ : ℝ → Space → ℂ := fun ρ y => ∫ r : ℝ, p r * Θ (put y ((c - y 3) * r) - put x ((c - x 3) * ρ))
  have cp (a : ℝ × Space → Space) (u : ℝ × Space → ℝ) (ha : Continuous a) (hu : Continuous u) : Continuous fun q => put (a q) (u q) := continuous_put.comp (ha.prodMk hu)
  have cΞ : Continuous (Function.uncurry Ξ) := by
    refine continuous_of_dominated (bound := fun r => ‖p r‖ * M) (fun q => ?_)
      (fun q => Eventually.of_forall fun r => ?_) (p.integrable.norm.mul_const M) (Eventually.of_forall fun r => ?_)
    · refine (p.continuous.mul (cΘ.comp ?_)).aestronglyMeasurable
      unfold put; fun_prop
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
    · refine continuous_const.mul (cΘ.comp ?_)
      unfold put; fun_prop
  have bΞ (q : ℝ × Space) : ‖Function.uncurry Ξ q‖ ≤ (∫ r, ‖p r‖) * M := by
    rw [← integral_mul_const]
    exact norm_integral_le_of_norm_le (p.integrable.norm.mul_const M) (Eventually.of_forall fun b => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _))
  have i1 : Integrable (Function.uncurry fun (ρ : ℝ) (y : Space) => p ρ * g y * Ξ ρ y) :=
    ((p.integrable (μ := volume)).mul_prod (g.integrable (μ := volume))).mul_bdd cΞ.aestronglyMeasurable (Eventually.of_forall bΞ)
  calc ∫ ρ, p ρ * ∫ y, g y * Ξ ρ y = ∫ ρ, ∫ y, p ρ * g y * Ξ ρ y := by simp only [← integral_const_mul, mul_assoc]
    _ = ∫ y, ∫ ρ, p ρ * g y * Ξ ρ y := integral_integral_swap i1
    _ = _ := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [mul_comm (p _) (g y), mul_assoc, integral_const_mul]
      by_cases hy : y ∈ tsupport g
      swap
      · simp [image_eq_zero_of_notMem_tsupport hy]
      congr 1
      have hα := sub_pos.mpr (h₀ x hx)
      have hβ := sub_pos.mpr (h₁ y hy)
      let θ : ℝ → ℂ := fun t => W (tr (put x 0) κ₀) (tr (t • e) (tr (put y 0) κ₁))
      obtain ⟨M', hM'⟩ := D.bounded (tr (put x 0) κ₀) (tr (put y 0) κ₁)
      have e2 (ρ r : ℝ) : Θ (put y ((c - y 3) * r) - put x ((c - x 3) * ρ)) = θ ((c - y 3) * r + (x 3 - c) * ρ) := by
        simp only [Θ, θ]
        rw [← D.shift (put x 0) κ₀, tr_tr, tr_tr]
        congr 3
        have hp (x : Space) (t : ℝ) : put x t = put x 0 + t • e := by rw [← put_add, zero_add]
        rw [hp y ((c - y 3) * r), hp x ((c - x 3) * ρ)]
        module
      simp only [Ξ, e2]
      rw [P.semigroup (θ := θ) ((D.continuous _ _).comp (by fun_prop)) (fun t => hM' _) (fun q cq iq hq => D.line _ _ q cq iq hq) hα hβ,
        D.smeared P (compact_tr k₀ _) (compact_tr k₁ _) ((h₁ y hy).trans (h₀ x hx)), integral_scaled p 0 (by linarith)]
      simp only [sub_zero, θ, show x 3 - c + (c - y 3) = x 3 - y 3 by ring]

/-! ## Removal of the smearing -/

/-- The Euclidean point of `x` and `y`, translated by `a` and `b`. -/
def eu (x y a b : Space) : Fin 2 → Fin 4 → ℂ := point ![a + put x 0, b + put y 0] ![-(x 3 * I), -(y 3 * I)]

theorem eu_zero (x y : Space) : eu x y 0 0 = euclidean ![x, y] := by
  funext j μ
  by_cases h : μ = 3
  · subst h; fin_cases j <;> simp [eu, point, euclidean, mul_comm]
  · fin_cases j <;> simp [eu, point, euclidean, h, put_of_ne]

theorem integral_two (H : (Fin 2 → Space) → ℂ) : ∫ x, H x = ∫ q : Space × Space, H ![q.1, q.2] :=
  ((volume_preserving_finTwoArrow Space).symm.integral_comp' (g := H)).symm

theorem smear_eu (C : (Fin 2 → Fin 4 → ℂ) → ℂ) (κ₀ κ₁ : Test) (x y : Space) :
    smear C (tr (put x 0) κ₀) (tr (put y 0) κ₁) ![-(x 3 * I), -(y 3 * I)] = ∫ q : Space × Space, κ₀ q.1 * κ₁ q.2 * C (eu x y q.1 q.2) := by
  haveI : (volume : Measure (Space × Space)).IsAddHaarMeasure := inferInstanceAs ((volume : Measure Space).prod volume).IsAddHaarMeasure
  rw [smear, integral_two, ← integral_add_right_eq_self _ (put x 0, put y 0)]
  simp [eu]

/-- The integrand is continuous. -/
theorem continuous_kernel (hC : DifferentiableOn ℂ C (tube 2)) (h : ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, y 3 < x 3) :
    Continuous fun q : (Space × Space) × (Space × Space) => f q.2.1 * g q.2.2 * C (eu q.2.1 q.2.2 q.1.1 q.1.2) := by
  let O : Set ((Space × Space) × (Space × Space)) := {q | q.2.2 3 < q.2.1 3}
  have hO : IsOpen O := isOpen_lt (by fun_prop) (by fun_prop)
  have hc : Continuous fun q : (Space × Space) × (Space × Space) => eu q.2.1 q.2.2 q.1.1 q.1.2 := by
    refine continuous_pi fun j => continuous_pi fun μ => ?_
    unfold eu point put
    fin_cases j <;> split_ifs <;> simp <;> fun_prop
  refine ContinuousOn.continuous_of_tsupport_subset (s := O) ?_ hO ?_
  · refine ContinuousOn.mul (by have := f.continuous; have := g.continuous; fun_prop) (hC.continuousOn.comp hc.continuousOn fun q hq => ?_)
    have hq' : q.2.2 3 < q.2.1 3 := hq
    exact point_mem _ (by simpa using hq')
  · let Z : Set ((Space × Space) × (Space × Space)) := {q | q.2.1 ∈ tsupport f ∧ q.2.2 ∈ tsupport g}
    have hZ : IsClosed Z := ((isClosed_tsupport f).preimage (by fun_prop)).inter ((isClosed_tsupport g).preimage (by fun_prop))
    refine (closure_minimal (fun q hq => ?_) hZ).trans fun q hq => h _ hq.1 _ hq.2
    by_contra hh
    refine hq ?_
    rcases not_and_or.mp hh with h | h <;> simp [image_eq_zero_of_notMem_tsupport h]

/-- The convolution of two functions is commutative, seen by a functional. -/
theorem swap_tr (w : Test →L[ℂ] ℂ) (u v : Test) : ∫ a, u a * w (tr a v) = ∫ a, v a * w (tr a u) := by
  have hi (u : Test) (k : ℕ) : Integrable fun a : Space => ‖u a‖ * (1 + ‖a‖) ^ k := by
    have h1 := (u.integrable_pow_mul (volume : Measure Space) 0).add (u.integrable_pow_mul (volume : Measure Space) k)
    refine (h1.const_mul (2 ^ k)).mono' (by have := u.continuous; fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun a => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h2 : (1 + ‖a‖) ^ k ≤ 2 ^ k * (1 + ‖a‖ ^ k) := by
      calc (1 + ‖a‖) ^ k ≤ (2 * max 1 ‖a‖) ^ k := by
            gcongr; linarith [le_max_left 1 ‖a‖, le_max_right 1 ‖a‖]
        _ = 2 ^ k * max 1 ‖a‖ ^ k := mul_pow _ _ _
        _ ≤ _ := by
          gcongr
          rcases max_cases 1 ‖a‖ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
          · simp
          · linarith
    simp only [Pi.add_apply, pow_zero, one_mul]
    calc ‖u a‖ * (1 + ‖a‖) ^ k ≤ ‖u a‖ * (2 ^ k * (1 + ‖a‖ ^ k)) := by gcongr
      _ = _ := by ring
  obtain ⟨F₁, h1, k1⟩ := exists_superposition (μ := volume) u (fun a : Space => a) u.continuous continuous_id (hi u) v
  obtain ⟨F₂, h2, k2⟩ := exists_superposition (μ := volume) v (fun a : Space => a) v.continuous continuous_id (hi v) u
  have : F₁ = F₂ := by
    ext x
    rw [h1, h2, ← integral_sub_left_eq_self _ volume x]
    exact integral_congr_ae (Eventually.of_forall fun a => by simp only [sub_sub_cancel]; ring)
  rw [k1, k2, this]

/-- The smearing functions and the slides can be exchanged. -/
theorem Pair.exchange (D : Pair W C) (F G κ₀ κ₁ : Test) :
    ∫ a, F a * ∫ b, G b * W κ₀ (tr (b - a) κ₁) = ∫ q : Space × Space, κ₀ q.1 * κ₁ q.2 * W F (tr (q.2 - q.1) G) := by
  obtain ⟨M, hM⟩ := D.bounded κ₀ G
  have mv (f g : Test) (a b : Space) : W f (tr (b - a) g) = W (tr a f) (tr b g) := by
    rw [← D.shift a f, tr_tr, add_sub_cancel]
  have i1 : Integrable (Function.uncurry fun a b : Space => F a * κ₁ b * W κ₀ (tr (b - a) G)) :=
    ((F.integrable (μ := volume)).mul_prod (κ₁.integrable (μ := volume))).mul_bdd (c := M)
      ((D.continuous κ₀ G).comp (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun q => hM _)
  obtain ⟨M', hM'⟩ := D.bounded F G
  have i2 : Integrable fun q : Space × Space => κ₀ q.1 * κ₁ q.2 * W F (tr (q.2 - q.1) G) :=
    ((κ₀.integrable (μ := volume)).mul_prod (κ₁.integrable (μ := volume))).mul_bdd (c := M')
      ((D.continuous F G).comp (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun q => hM' _)
  calc ∫ a, F a * ∫ b, G b * W κ₀ (tr (b - a) κ₁) = ∫ a, F a * ∫ b, κ₁ b * W κ₀ (tr (b - a) G) := by
        refine integral_congr_ae (Eventually.of_forall fun a => ?_)
        obtain ⟨w, hw⟩ := D.right (tr a κ₀)
        have := swap_tr w G κ₁
        simp only [hw, ← mv] at this
        simp only [this]
    _ = ∫ a, ∫ b, F a * κ₁ b * W κ₀ (tr (b - a) G) := by simp only [← integral_const_mul, mul_assoc]
    _ = ∫ b, ∫ a, F a * κ₁ b * W κ₀ (tr (b - a) G) := integral_integral_swap i1
    _ = ∫ b, ∫ a, κ₀ a * κ₁ b * W F (tr (b - a) G) := by
        refine integral_congr_ae (Eventually.of_forall fun b => ?_)
        obtain ⟨w, hw⟩ := D.left (tr b G)
        have := swap_tr w F κ₀
        simp only [hw, ← mv] at this
        simp only [mul_comm _ (κ₁ b), mul_assoc, integral_const_mul, this]
    _ = _ := (integral_prod_symm _ i2).symm

/-- A continuous function on pairs whose integral against all products of test functions vanishes is zero at the origin. -/
theorem eq_zero_of_products {Δ : Space × Space → ℂ} (hΔ : Continuous Δ)
    (h : ∀ κ₀ κ₁ : Test, HasCompactSupport κ₀ → HasCompactSupport κ₁ → ∫ q : Space × Space, κ₀ q.1 * κ₁ q.2 * Δ q = 0) : Δ 0 = 0 := by
  by_contra hne
  have e0 : 0 < ‖Δ 0‖ / 2 := by have := norm_pos_iff.mpr hne; positivity
  obtain ⟨r, r0, hr⟩ := Metric.continuous_iff.mp hΔ 0 _ e0
  let b : ContDiffBump (0 : Space) := ⟨r / 2, r, by positivity, by linarith⟩
  have hs : HasCompactSupport fun x => ((b.normed volume x : ℝ) : ℂ) := b.hasCompactSupport_normed.comp_left ofReal_zero
  let κ : Test := hs.toSchwartzMap (ofRealCLM.contDiff.comp b.contDiff_normed)
  have hκ (v : Space) : κ v = (b.normed volume v : ℝ) := rfl
  have n0 (v : Space) : 0 ≤ b.normed volume v := b.nonneg_normed v
  have i1 : ∫ v, κ v = 1 := (integral_ofReal (𝕜 := ℂ) (f := b.normed volume)).trans (by rw [b.integral_normed]; simp)
  have iκ : Integrable fun q : Space × Space => κ q.1 * κ q.2 := (κ.integrable (μ := volume)).mul_prod (κ.integrable (μ := volume))
  have ik : Integrable fun q : Space × Space => κ q.1 * κ q.2 * Δ q := by
    refine Continuous.integrable_of_hasCompactSupport (by have := κ.continuous; fun_prop) ?_
    refine HasCompactSupport.intro (hs.isCompact.prod hs.isCompact) fun q hq => ?_
    rcases not_and_or.mp hq with h | h <;> simp [show κ _ = 0 from image_eq_zero_of_notMem_tsupport h]
  have one : ∫ q : Space × Space, κ q.1 * κ q.2 = 1 := by
    have := integral_prod_mul (μ := (volume : Measure Space)) (ν := (volume : Measure Space)) κ κ
    rw [i1, one_mul] at this; exact this
  have k1 : Δ 0 = ∫ q : Space × Space, κ q.1 * κ q.2 * (Δ 0 - Δ q) := by
    simp only [mul_sub]
    rw [integral_sub (iκ.mul_const _) ik, integral_mul_const, one, h κ κ hs hs]; simp
  have k2 : ‖∫ q : Space × Space, κ q.1 * κ q.2 * (Δ 0 - Δ q)‖ ≤ ∫ q : Space × Space, ‖κ q.1 * κ q.2‖ * (‖Δ 0‖ / 2) := by
    refine norm_integral_le_of_norm_le (iκ.norm.mul_const _) (Eventually.of_forall fun q => ?_)
    rw [norm_mul]
    by_cases hq : q.1 ∈ Metric.ball 0 r ∧ q.2 ∈ Metric.ball 0 r
    · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [← dist_eq_norm, dist_comm]
      refine (hr q ?_).le
      rw [Prod.dist_eq]; exact max_lt hq.1 hq.2
    · have : κ q.1 * κ q.2 = 0 := by
        have z (v : Space) (hv : v ∉ Metric.ball 0 r) : κ v = 0 := by
          have : v ∉ Function.support (b.normed (volume : Measure Space)) := by rw [b.support_normed_eq]; exact hv
          rw [hκ, Function.notMem_support.mp this]; simp
        rcases not_and_or.mp hq with h | h <;> simp [z _ h]
      simp [this]
  have k3 : ∫ q : Space × Space, ‖κ q.1 * κ q.2‖ = 1 := by
    have : (fun q : Space × Space => ((‖κ q.1 * κ q.2‖ : ℝ) : ℂ)) = fun q => κ q.1 * κ q.2 := by
      funext q
      rw [norm_mul, hκ, hκ, norm_real, norm_real, Real.norm_of_nonneg (n0 _), Real.norm_of_nonneg (n0 _)]; push_cast; rfl
    have h2 : ((∫ q : Space × Space, ‖κ q.1 * κ q.2‖ : ℝ) : ℂ) = 1 :=
      (integral_ofReal (𝕜 := ℂ)).symm.trans ((congrArg (fun φ : Space × Space → ℂ => ∫ q, φ q) this).trans one)
    exact_mod_cast h2
  rw [← k1, integral_mul_const, k3] at k2
  linarith

/-- The Euclidean two-point function of `f` above and `g` below the time `c`. -/
theorem Pair.euclid (D : Pair W C) (P : Profile p) (hf : HasCompactSupport f) (hg : HasCompactSupport g) (h₀ : ∀ x ∈ tsupport f, c < x 3)
    (h₁ : ∀ x ∈ tsupport g, x 3 < c) (hF : IsSlide p c f F) (hG : IsSlide p c g G) :
    ∫ y : Fin 2 → Space, f (y 0) * g (y 1) * C (euclidean y) = W F G := by
  have cH := continuous_kernel D.analytic fun x hx y hy => (h₁ y hy).trans (h₀ x hx)
  have hK : IsCompact (tsupport f ×ˢ tsupport g) := hf.isCompact.prod hg.isCompact
  have off (x y : Space) (h : (x, y) ∉ tsupport f ×ˢ tsupport g) : f x * g y = 0 := by
    rcases not_and_or.mp h with h | h <;> simp [image_eq_zero_of_notMem_tsupport h]
  let E : Space × Space → ℂ := fun q => ∫ z : Space × Space, f z.1 * g z.2 * C (eu z.1 z.2 q.1 q.2)
  have eE : E = fun q => ∫ z in tsupport f ×ˢ tsupport g, f z.1 * g z.2 * C (eu z.1 z.2 q.1 q.2) := funext fun q =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [off z.1 z.2 hz, zero_mul]).symm
  have cE : Continuous E := by
    rw [eE]
    exact continuous_parametric_integral_of_continuous (f := fun q z : Space × Space => f z.1 * g z.2 * C (eu z.1 z.2 q.1 q.2)) cH hK
  have cL : Continuous fun q : Space × Space => W F (tr (q.2 - q.1) G) := (D.continuous F G).comp (by fun_prop)
  have key := eq_zero_of_products (cL.sub cE) fun κ₀ κ₁ k₀ k₁ => by
    have cκ : Continuous fun q : Space × Space => κ₀ q.1 * κ₁ q.2 := by have := κ₀.continuous; have := κ₁.continuous; fun_prop
    have sκ (q : Space × Space) (hq : q ∉ tsupport κ₀ ×ˢ tsupport κ₁) : κ₀ q.1 * κ₁ q.2 = 0 := by
      rcases not_and_or.mp hq with h | h <;> simp [image_eq_zero_of_notMem_tsupport h]
    have ic {φ : Space × Space → ℂ} (hφ : Continuous φ) : Integrable fun q => κ₀ q.1 * κ₁ q.2 * φ q :=
      (cκ.mul hφ).integrable_of_hasCompactSupport (HasCompactSupport.intro (k₀.isCompact.prod k₁.isCompact) fun q hq => by
        change κ₀ q.1 * κ₁ q.2 * φ q = 0; rw [sκ q hq, zero_mul])
    have iH : Integrable (Function.uncurry fun q z : Space × Space => κ₀ q.1 * κ₁ q.2 * (f z.1 * g z.2 * C (eu z.1 z.2 q.1 q.2))) := by
      refine ((cκ.comp continuous_fst).mul cH).integrable_of_hasCompactSupport
        (HasCompactSupport.intro ((k₀.isCompact.prod k₁.isCompact).prod hK) fun q hq => ?_)
      change κ₀ q.1.1 * κ₁ q.1.2 * (f q.2.1 * g q.2.2 * C (eu q.2.1 q.2.2 q.1.1 q.1.2)) = 0
      rcases not_and_or.mp hq with h | h
      · rw [sκ q.1 h, zero_mul]
      · rw [off q.2.1 q.2.2 h, zero_mul, mul_zero]
    have iz : Integrable fun z : Space × Space => f z.1 * (g z.2 * smear C (tr (put z.1 0) κ₀) (tr (put z.2 0) κ₁) ![-(z.1 3 * I), -(z.2 3 * I)]) := by
      refine iH.integral_prod_right.congr (Eventually.of_forall fun z => ?_)
      simp only [Function.uncurry, smear_eu, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun q => by simp only; ring)
    have R : ∫ x, f x * ∫ y, g y * smear C (tr (put x 0) κ₀) (tr (put y 0) κ₁) ![-(x 3 * I), -(y 3 * I)] = ∫ q : Space × Space, κ₀ q.1 * κ₁ q.2 * E q := by
      calc _ = ∫ z : Space × Space, f z.1 * (g z.2 * smear C (tr (put z.1 0) κ₀) (tr (put z.2 0) κ₁) ![-(z.1 3 * I), -(z.2 3 * I)]) := by
            simp only [← integral_const_mul]; exact (integral_prod _ iz).symm
        _ = ∫ z : Space × Space, ∫ q : Space × Space, κ₀ q.1 * κ₁ q.2 * (f z.1 * g z.2 * C (eu z.1 z.2 q.1 q.2)) := by
            refine integral_congr_ae (Eventually.of_forall fun z => ?_)
            simp only [smear_eu, ← integral_const_mul]
            exact integral_congr_ae (Eventually.of_forall fun q => by simp only; ring)
        _ = ∫ q : Space × Space, ∫ z : Space × Space, κ₀ q.1 * κ₁ q.2 * (f z.1 * g z.2 * C (eu z.1 z.2 q.1 q.2)) := (integral_integral_swap iH).symm
        _ = _ := by simp only [integral_const_mul, E]
    have L := D.expand P h₀ h₁ hF hG k₀ k₁
    rw [D.exchange, R] at L
    change ∫ q : Space × Space, κ₀ q.1 * κ₁ q.2 * (W F (tr (q.2 - q.1) G) - E q) = 0
    simp only [mul_sub]
    rw [integral_sub (ic cL) (ic cE), L, sub_self]
  have key' : W F (tr ((0 : Space) - 0) G) - ∫ z : Space × Space, f z.1 * g z.2 * C (eu z.1 z.2 0 0) = 0 := key
  simp only [sub_zero, tr_zero, eu_zero, sub_eq_zero] at key'
  rw [key', integral_two]
  rfl

end
end TargetReconstruction.Scaling
