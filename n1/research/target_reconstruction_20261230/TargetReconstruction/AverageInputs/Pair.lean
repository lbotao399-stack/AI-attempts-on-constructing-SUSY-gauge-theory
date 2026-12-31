import TargetReconstruction.Statements.AverageInputs
import TargetReconstruction.ScalingClause.Limit
import TargetReconstruction.WickClause

/-! # Interaction from one reflected pair -/

namespace TargetReconstruction
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

namespace Average.Pair
open Scaling

variable {f g : Test} {T : QuantumTheory} {Ω : T.domain}

/-- The time reflection in the pair hypothesis agrees with the one used for slides. -/
theorem reflection (x : Space) : TargetReconstruction.flip x = Scaling.flip x := by
  rw [flip_apply, TargetReconstruction.flip, put, sub_eq_add_neg, ← neg_smul]
  rw [show -(2 * x 3) = -(x 3) - x 3 by ring]
  rfl

/-- Reflection carries the support of the second function into the support of the first. -/
theorem support (h : ∀ x, f (Scaling.flip x) = conj (g x)) :
    ∀ x ∈ tsupport g, Scaling.flip x ∈ tsupport f := by
  have hc : IsClosed (Scaling.flip ⁻¹' tsupport f) :=
    (isClosed_tsupport f).preimage Scaling.flip.continuous
  refine fun x hx => closure_minimal (fun y hy => ?_) hc hx
  refine subset_tsupport _ fun he => hy ?_
  rw [h] at he
  simpa using he

/-- The reflected functions lie on opposite sides of time zero and their slides are conjugates. -/
theorem slides {p : 𝓢(ℝ, ℂ)} (P : Profile p) (hs : Separated f g)
    (h : ∀ x, f (TargetReconstruction.flip x) = conj (g x)) :
    (∀ x ∈ tsupport f, 0 < x 3) ∧ (∀ x ∈ tsupport g, x 3 < 0) ∧
    ∃ G : Test, IsSlide p 0 f (cj G) ∧ IsSlide p 0 g G ∧ ∫ x, G x = ∫ x, g x := by
  simp only [reflection] at h
  have fe (x : Space) : f x = conj (g (put x (-(x 3)))) := by
    simpa only [flip_apply, put_three, put_put, neg_neg, put_self] using h (Scaling.flip x)
  have h' (x : Space) : g (Scaling.flip x) = conj (f x) := by
    rw [fe x, flip_apply, conj_conj]
  have f3 : ∀ x ∈ tsupport f, 0 < x 3 := fun x hx => by
    have := hs.2.2 x hx _ (support h' x hx)
    rw [flip_apply, put_three] at this
    linarith
  have g3 : ∀ x ∈ tsupport g, x 3 < 0 := fun x hx => by
    have := hs.2.2 _ (support h x hx) x hx
    rw [flip_apply, put_three] at this
    linarith
  obtain ⟨F, G, hF, hG⟩ := exists_slides p hs.1 hs.2.1 f3 g3
  have k : F = cj G := by
    ext x
    rw [cj_apply, hF.eq, hG.eq, ← integral_conj, ← integral_neg_eq_self]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    simp only [kern, fe, put_put, put_three, neg_neg, zero_sub, map_mul, conj_ofReal, abs_neg, ← P.symm]
    congr 3
    rw [inv_neg, neg_mul, neg_neg]
  refine ⟨f3, g3, G, k ▸ hF, hG, ?_⟩
  have i := hG.integral_mul' (Φ := fun _ => 1) (M := 1)
    (fun x hx => by have := g3 x hx; linarith) continuous_const (by simp)
  simpa only [mul_one, P.integral] using i

/-- A positive scale determines the dilated test function uniquely. -/
theorem dilate_eq {r : ℝ} (hr : 0 < r) (h : ∀ x, g (r • x) = f x) : g = dil r f := by
  ext x
  rw [dil_eq hr, ← h, smul_inv_smul₀ hr.ne']

/-- A nonzero logarithmic limit forces any finite power limit of the same sequence to vanish. -/
theorem power_zero {r : ℕ → ℝ} {w : ℕ → ℂ} {c a : ℂ} {d : ℝ}
    (r0 : ∀ n, 0 < r n) (hr : Tendsto r atTop (𝓝 0)) (hc : c ≠ 0)
    (hl : Tendsto (fun n => (((r n)⁻¹ ^ 2 * Real.log (r n) ^ 2 : ℝ) : ℂ) * w n) atTop (𝓝 c))
    (ha : Tendsto (fun n => (((r n) ^ (-d) : ℝ) : ℂ) * w n) atTop (𝓝 a)) : a = 0 := by
  have hr' : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hr, Eventually.of_forall r0⟩
  rcases le_or_gt d 2 with hd | hd
  · have k := (((continuous_ofReal.tendsto _).comp (tendsto_rpow_div_log (sub_nonneg.mpr hd))).comp hr').mul hl
    rw [ofReal_zero, zero_mul] at k
    refine tendsto_nhds_unique ha (k.congr' ?_)
    filter_upwards [hr.eventually (Iio_mem_nhds one_pos)] with n (h1 : r n < 1)
    simp only [Function.comp_apply]
    rw [← mul_assoc, ← ofReal_mul]
    congr 2
    have l : Real.log (r n) ≠ 0 := (Real.log_neg (r0 n) h1).ne
    rw [show -d = (2 - d) - (2 : ℕ) by push_cast; ring, Real.rpow_sub (r0 n) (2 - d), Real.rpow_natCast]
    field_simp
  · exfalso
    refine hc (tendsto_nhds_unique hl ?_)
    have k := (((continuous_ofReal.tendsto _).comp (tendsto_rpow_log (sub_pos.mpr hd))).comp hr').mul ha
    rw [ofReal_zero, zero_mul] at k
    refine k.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [← mul_assoc, ← ofReal_mul]
    congr 2
    rw [show -d = -(d - 2) - (2 : ℕ) by push_cast; ring, Real.rpow_sub (r0 n) (-(d - 2)),
      Real.rpow_natCast, Real.rpow_neg (r0 n).le]
    have := (Real.rpow_pos_of_pos (r0 n) (d - 2)).ne'
    have := (r0 n).ne'
    field_simp

/-- A zero diagonal limit for a test of nonzero integral forces all limits to vanish. -/
theorem all_zero (hW : IsWightman T) (hΩ : (Ω : T.H) = T.vacuum) {Λ : Test → Test → ℂ} {d : ℝ}
    (lim : ∀ f g, Tendsto (fun s : ℝ => ((s ^ (-d) : ℝ) : ℂ) * T.twoPoint Ω (dil s f) (dil s g))
      (𝓝[>] 0) (𝓝 (Λ f g))) (G : Test) (hi : ∫ x, G x ≠ 0) (hz : Λ (cj G) G = 0) :
    ∀ f g, Λ f g = 0 := by
  let z := (∫ x, G x)⁻¹
  have hi' : ∫ x, (z • G) x = 1 := by
    simp only [smul_apply, smul_eq_mul, integral_const_mul]
    exact inv_mul_cancel₀ hi
  refine limit_zero hW hΩ lim (z • G) hi' ?_
  have l := (lim (cj G) G).const_mul (conj z * z)
  rw [hz, mul_zero] at l
  refine tendsto_nhds_unique (lim _ _) (l.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  have he : dil s (z • G) = z • dil s G := by ext x; simp [dil_eq hs]
  simp only [twoPoint_eq hW hΩ, ← cj_dil hs, cj_cj, he, vec_smul hW, Submodule.coe_smul,
    inner_smul_left, inner_smul_right]
  ring

/-- The power limit vanishes on the slides of the given pair, hence everywhere. -/
theorem scaling (hW : IsWightman T) (hΩ : (Ω : T.H) = T.vacuum) (hL : LogarithmicPair T)
    {Λ : Test → Test → ℂ} {d : ℝ}
    (lim : ∀ f g, Tendsto (fun s : ℝ => ((s ^ (-d) : ℝ) : ℂ) * T.twoPoint Ω (dil s f) (dil s g))
      (𝓝[>] 0) (𝓝 (Λ f g))) : ∀ f g, Λ f g = 0 := by
  obtain ⟨r, f, g, f', g', c, r0, hr, hs, href, hi, hf', hg', hc, hl⟩ := hL
  obtain ⟨p, P⟩ := exists_profile
  obtain ⟨f3, g3, G, hF, hG, hI⟩ := slides P hs href
  obtain ⟨C, D, hE⟩ := exists_pair hW hΩ
  refine all_zero hW hΩ lim G (hI ▸ hi) ?_
  have hr' : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hr, Eventually.of_forall r0⟩
  refine power_zero (d := d) r0 hr hc hl (((lim (cj G) G).comp hr').congr fun n => ?_)
  simp only [Function.comp_apply]
  rw [dilate_eq (r0 n) (hf' n), dilate_eq (r0 n) (hg' n),
    D.euclid_dil hE P hs.1 hs.2.1 f3 g3 hF hG (r0 n)]

/-- The nonzero logarithmic limit rules out an identically zero real-time two-point function. -/
theorem twoPoint_ne_zero (hT : IsWightman T) (h : LogarithmicPair T) :
    ∃ f g, T.twoPoint (Wick.vac hT) f g ≠ 0 := by
  by_contra hno
  push Not at hno
  obtain ⟨r, f, g, f', g', c, r0, -, hs, -, -, hf', hg', hc, hl⟩ := h
  simp only [fun n => Wick.euclideanTwoPoint_zero hT hno
    (Wick.dilate_separated (r0 n) (hf' n) (hg' n) hs), mul_zero] at hl
  exact hc (tendsto_nhds_unique hl tendsto_const_nhds)

end Average.Pair

/-- A logarithmic limit for one reflected pair and a Wick defect imply interaction. -/
theorem interactionFromPair : InteractionFromPair := by
  intro T hT hl hw Ω hΩ
  obtain rfl : Ω = Wick.vac hT := Subtype.ext hΩ
  refine ⟨Average.Pair.twoPoint_ne_zero hT hl, ?_, ?_⟩
  · rintro ⟨d, Λ, ⟨f, g, hne⟩, hΛ⟩
    have lim (u v : Test) := hΛ u v (fun s => Scaling.dil s u) (fun s => Scaling.dil s v)
      (fun s hs => Scaling.dil_smul hs u) fun s hs => Scaling.dil_smul hs v
    exact hne (Average.Pair.scaling hT (Ω := Wick.vac hT) rfl hl lim f g)
  · obtain ⟨l, f, hf, hne⟩ := Wick.wick hT hw
    exact ⟨l, f, hf, hne⟩

end
end TargetReconstruction
