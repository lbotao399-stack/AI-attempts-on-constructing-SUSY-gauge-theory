import TargetReconstruction.ScalingClause.Defs
import TargetReconstruction.BoundaryValues.Tensor

/-! # Moving a test function to a fixed time

`exists_slide`: the damped superposition of the time slices of `g` is a Schwartz function. `IsSlide.dilate`: it commutes with dilations.
`IsSlide.integral_mul`: its integral against a bounded continuous function. -/

namespace TargetReconstruction.Scaling
open Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

/-! ## The factor `1 / (c - σ)` -/

/-- A smooth function of moderate growth, with a lower bound, that is `1 / (c - σ)` on a compact set on one side of `c`. -/
theorem exists_inverse {s c : ℝ} (hs : s = 1 ∨ s = -1) {K : Set ℝ} (hK : IsCompact K) (h : ∀ σ ∈ K, 0 < s * (c - σ)) :
    ∃ l : ℝ → ℝ, l.HasTemperateGrowth ∧ (∃ δ > 0, ∀ σ, δ ≤ s * l σ) ∧ ∀ σ ∈ K, l σ = (c - σ)⁻¹ := by
  obtain ⟨a, b, a0, b0, hab⟩ : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ σ ∈ K, a ≤ s * (c - σ) ∧ s * (c - σ) ≤ b := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, 1, one_pos, one_pos, by simp⟩
    have hc : ContinuousOn (fun σ => s * (c - σ)) K := by fun_prop
    obtain ⟨x, hx, h1⟩ := hK.exists_isMinOn hne hc
    obtain ⟨y, hy, h2⟩ := hK.exists_isMaxOn hne hc
    exact ⟨_, _, h x hx, h y hy, fun σ hσ => ⟨h1 hσ, h2 hσ⟩⟩
  have ss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  let S := Real.smoothTransition
  let m : ℝ → ℝ := fun σ => s * (c - σ)
  let x₁ : ℝ → ℝ := fun σ => S (2 / a * m σ - 1)
  let x : ℝ → ℝ := fun σ => x₁ σ * S (b + 1 - m σ)
  let q : ℝ → ℝ := fun σ => x₁ σ * m σ + (1 - x₁ σ)
  have cS : ContDiff ℝ ∞ S := Real.smoothTransition.contDiff
  have cm : ContDiff ℝ ∞ m := by fun_prop
  have c1 : ContDiff ℝ ∞ x₁ := cS.comp (by fun_prop)
  have cx : ContDiff ℝ ∞ x := c1.mul (cS.comp (by fun_prop))
  have cq : ContDiff ℝ ∞ q := by fun_prop
  have S0 (t : ℝ) : 0 ≤ S t := Real.smoothTransition.nonneg t
  have S1 (t : ℝ) : S t ≤ 1 := Real.smoothTransition.le_one t
  have low (σ : ℝ) (hσ : m σ ≤ a / 2) : x₁ σ = 0 := Real.smoothTransition.zero_of_nonpos (by
    have : 2 / a * m σ ≤ 2 / a * (a / 2) := by gcongr
    have e : 2 / a * (a / 2) = 1 := by field_simp
    linarith)
  have q0 (σ : ℝ) : 0 < q σ := by
    rcases le_or_gt (m σ) (a / 2) with hσ | hσ
    · simp [q, low σ hσ]
    · have : 0 < m σ := by linarith
      rcases (S0 (2 / a * m σ - 1)).eq_or_lt with e | e
      · simp [q, x₁, ← e]
      · have := mul_pos e this; have := S1 (2 / a * m σ - 1); show 0 < S _ * m σ + (1 - S _); linarith
  have x0 (σ : ℝ) : 0 ≤ x σ := mul_nonneg (S0 _) (S0 _)
  have x1 (σ : ℝ) : x σ ≤ 1 := mul_le_one₀ (S1 _) (S0 _) (S1 _)
  have supp (σ : ℝ) (hσ : x σ ≠ 0) : a / 2 ≤ m σ ∧ m σ ≤ b + 1 := by
    constructor
    · by_contra hh; exact hσ (by simp [x, low σ (by linarith)])
    · by_contra hh; exact hσ (by simp only [x]; rw [show S (b + 1 - m σ) = 0 from Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero])
  have cs : HasCompactSupport fun σ => x σ / q σ := by
    refine HasCompactSupport.intro (isCompact_Icc (a := c - (b + 1)) (b := c + (b + 1))) fun σ hσ => ?_
    have : x σ = 0 := by
      by_contra hh
      obtain ⟨h1, h2⟩ := supp σ hh
      have h3 : |c - σ| ≤ b + 1 := by
        rcases hs with rfl | rfl <;> simp only [m] at h1 h2 <;> rw [abs_le] <;> constructor <;> linarith
      rw [abs_le] at h3
      exact hσ ⟨by linarith, by linarith⟩
    simp [this]
  have tx : x.HasTemperateGrowth := by
    refine HasCompactSupport.hasTemperateGrowth ?_ cx
    refine cs.mono fun σ hσ => ?_
    exact div_ne_zero hσ (q0 σ).ne'
  refine ⟨fun σ => s * (x σ / q σ + (1 - x σ)), ?_, ⟨min 1 (b + 2)⁻¹, by positivity, fun σ => ?_⟩, fun σ hσ => ?_⟩
  · have := cs.hasTemperateGrowth (cx.div cq fun σ => (q0 σ).ne')
    fun_prop
  · rw [← mul_assoc, ss, one_mul]
    by_cases hx : x σ = 0
    · simp [hx]
    obtain ⟨h1, h2⟩ := supp σ hx
    have hq : q σ ≤ b + 2 := by
      have h3 := S0 (2 / a * m σ - 1); have h4 := S1 (2 / a * m σ - 1)
      show S _ * m σ + (1 - S _) ≤ b + 2
      nlinarith
    have hd : (b + 2)⁻¹ ≤ (q σ)⁻¹ := inv_anti₀ (q0 σ) hq
    have h5 : min 1 (b + 2)⁻¹ * x σ ≤ x σ / q σ := by
      rw [mul_comm, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hd) (x0 σ)
    have h6 : min 1 (b + 2)⁻¹ * (1 - x σ) ≤ 1 - x σ := mul_le_of_le_one_left (by linarith [x1 σ]) (min_le_left _ _)
    linarith
  · obtain ⟨h1, h2⟩ := hab σ hσ
    have e1 : x₁ σ = 1 := Real.smoothTransition.one_of_one_le (by
      have : 2 / a * a ≤ 2 / a * m σ := by gcongr
      have e : 2 / a * a = 2 := by field_simp
      linarith)
    have e2 : S (b + 1 - m σ) = 1 := Real.smoothTransition.one_of_one_le (by simp only [m]; linarith)
    have e3 : x σ = 1 := by simp only [x, e1, e2, mul_one]
    have e4 : q σ = s * (c - σ) := by simp only [q, e1]; simp [m]
    have hs0 : s ≠ 0 := by rintro rfl; simp at ss
    simp only [e3, e4, sub_self, add_zero, one_div, mul_inv]
    rw [← mul_assoc, mul_inv_cancel₀ hs0, one_mul]

/-! ## The slide -/

instance : (volume : Measure (ℝ × Space)).IsAddHaarMeasure :=
  inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure Space)).IsAddHaarMeasure

/-- A Schwartz function on space-time that is `p` on the time axis. -/
theorem exists_axis (p : 𝓢(ℝ, ℂ)) : ∃ P : Test, ∀ t : ℝ, P (t • e) = p t := by
  let b : 𝓢(ℝ, ℂ) := Boundary.hasCompactSupport_bump.toSchwartzMap (Boundary.contDiff_bump (E := ℝ))
  have hb : b 0 = 1 := by
    show ((Boundary.bump ℝ 0 : ℝ) : ℂ) = 1
    rw [(Boundary.bump ℝ).one_of_mem_closedBall (by simp [Boundary.bump])]; simp
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (EuclideanSpace.equiv (Fin 4) ℝ) (Boundary.tensor ![b, b, b, p]), fun t => ?_⟩
  show ∏ j, (![b, b, b, p] : Fin 4 → 𝓢(ℝ, ℂ)) j ((t • e) j) = p t
  simp [Fin.prod_univ_four, e, hb]

/-- `(σ, x) ↦ put x σ` as a linear map. -/
def putL : ℝ × Space →L[ℝ] Space := ContinuousLinearMap.snd ℝ ℝ Space +
  (ContinuousLinearMap.fst ℝ ℝ Space - (EuclideanSpace.proj 3).comp (ContinuousLinearMap.snd ℝ ℝ Space)).smulRight e

@[simp] theorem putL_apply (q : ℝ × Space) : putL q = put q.2 q.1 := rfl

theorem abs_three_le (x : Space) : |x 3| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x 3

/-- The kernel of the slide is a Schwartz function of `(σ, x)`. -/
theorem exists_kernel (p : 𝓢(ℝ, ℂ)) {s c : ℝ} (hs : s = 1 ∨ s = -1) (g : Test) (hg : HasCompactSupport g)
    (h : ∀ x ∈ tsupport g, 0 < s * (c - x 3)) : ∃ Γ : 𝓢(ℝ × Space, ℂ), ∀ q, Γ q = kern p c g q.1 q.2 := by
  obtain ⟨P, hP⟩ := exists_axis p
  have hK : IsCompact ((fun x : Space => x 3) '' tsupport g) := hg.isCompact.image (by fun_prop)
  obtain ⟨l, tl, ⟨δ, δ0, hδ⟩, hl⟩ := exists_inverse hs hK (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)
  have hδ' (σ : ℝ) : δ ≤ |l σ| := (hδ σ).trans (by rcases hs with rfl | rfl <;> [simpa using le_abs_self _; simpa using neg_le_abs _])
  let ψ : ℝ × Space → Fin 2 → Space := fun q =>
    ContinuousLinearMap.single ℝ (fun _ : Fin 2 => Space) 0 (putL q) + (l q.1 * q.2 3) • (Pi.single 1 e : Fin 2 → Space)
  have ψ0 (q) : ψ q 0 = put q.2 q.1 := by simp [ψ]
  have ψ1 (q) : ψ q 1 = (l q.1 * q.2 3) • e := by simp [ψ]
  have t1 : (fun q : ℝ × Space => l q.1).HasTemperateGrowth := tl.comp (ContinuousLinearMap.fst ℝ ℝ Space).hasTemperateGrowth
  have t2 : (fun q : ℝ × Space => q.2 3).HasTemperateGrowth :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).comp (ContinuousLinearMap.snd ℝ ℝ Space)).hasTemperateGrowth
  have tψ : ψ.HasTemperateGrowth :=
    ((ContinuousLinearMap.single ℝ (fun _ : Fin 2 => Space) 0).comp putL).hasTemperateGrowth.fun_add
      ((t1.fun_mul t2).fun_smul (.const _))
  have up : ∀ q, ‖q‖ ≤ (3 + δ⁻¹) * (1 + ‖ψ q‖) ^ 1 := by
    intro q
    have h0 : ‖put q.2 q.1‖ ≤ ‖ψ q‖ := by rw [← ψ0]; exact norm_le_pi_norm _ 0
    have h1 : |l q.1| * |q.2 3| ≤ ‖ψ q‖ := by
      have := norm_le_pi_norm (ψ q) 1
      rwa [ψ1, norm_smul, norm_e, mul_one, Real.norm_eq_abs, abs_mul] at this
    have h2 : |q.1| ≤ ‖ψ q‖ := by
      have := abs_three_le (put q.2 q.1); rw [put_three] at this; exact this.trans h0
    have h3 : |q.2 3| ≤ δ⁻¹ * ‖ψ q‖ := by
      rw [inv_mul_eq_div, le_div_iff₀ δ0, mul_comm]
      exact (mul_le_mul_of_nonneg_right (hδ' _) (abs_nonneg _)).trans h1
    have h4 : ‖q.2‖ ≤ ‖put q.2 q.1‖ + (|q.1| + |q.2 3|) := by
      have e1 : q.2 = put q.2 q.1 - (q.1 - q.2 3) • e := by simp [put]
      calc ‖q.2‖ = ‖put q.2 q.1 - (q.1 - q.2 3) • e‖ := by rw [← e1]
        _ ≤ ‖put q.2 q.1‖ + ‖(q.1 - q.2 3) • e‖ := norm_sub_le _ _
        _ ≤ _ := by rw [norm_smul, norm_e, mul_one, Real.norm_eq_abs]; gcongr; exact abs_sub _ _
    have δi : 0 < δ⁻¹ := by positivity
    have n0 := norm_nonneg (ψ q)
    rw [Prod.norm_def, pow_one]
    refine max_le ?_ ?_
    · rw [Real.norm_eq_abs]; nlinarith
    · nlinarith
  have tc : (fun q : ℝ × Space => ((s * l q.1 : ℝ) : ℂ)).HasTemperateGrowth :=
    Function.HasTemperateGrowth.comp Function.Complex.hasTemperateGrowth_ofReal ((Function.HasTemperateGrowth.const s).fun_mul t1)
  refine ⟨SchwartzMap.smulLeftCLM ℂ (fun q : ℝ × Space => ((s * l q.1 : ℝ) : ℂ))
    (SchwartzMap.compCLM ℂ tψ ⟨1, _, up⟩ (Boundary.tensor ![g, P])), fun q => ?_⟩
  rw [SchwartzMap.smulLeftCLM_apply_apply tc]
  show ((s * l q.1 : ℝ) : ℂ) • ∏ j, (![g, P] : Fin 2 → Test) j (ψ q j) = _
  rw [Fin.prod_univ_two, ψ0, ψ1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hP, kern]
  by_cases hq : put q.2 q.1 ∈ tsupport g
  · have e1 : l q.1 = (c - q.1)⁻¹ := hl _ ⟨_, hq, put_three _ _⟩
    have e2 : s * (c - q.1)⁻¹ = |c - q.1|⁻¹ := by
      have := h _ hq; rw [put_three] at this
      rcases hs with rfl | rfl
      · rw [one_mul, abs_of_pos (by linarith)]
      · rw [abs_of_neg (by linarith), inv_neg]; ring
    rw [e1, e2, smul_eq_mul]; ring
  · simp [image_eq_zero_of_notMem_tsupport hq]

/-- The slide of a function with compact support on one side of `c` exists. -/
theorem exists_slide (p : 𝓢(ℝ, ℂ)) {s c : ℝ} (hs : s = 1 ∨ s = -1) (g : Test) (hg : HasCompactSupport g)
    (h : ∀ x ∈ tsupport g, 0 < s * (c - x 3)) : ∃ G : Test, IsSlide p c g G := by
  obtain ⟨Γ, hΓ⟩ := exists_kernel p hs g hg h
  have ha : AntilipschitzWith 1 (ContinuousLinearMap.inr ℝ ℝ Space) := AntilipschitzWith.of_le_mul_dist fun x y => by
    simp [Prod.dist_eq]
  let R : 𝓢(ℝ × Space, ℂ) →L[ℂ] Test := SchwartzMap.compCLMOfAntilipschitz ℂ (ContinuousLinearMap.inr ℝ ℝ Space).hasTemperateGrowth ha
  let G : ℝ → Test := fun σ => R (tr (-σ, 0) Γ)
  have hG (σ : ℝ) (x : Space) : G σ x = kern p c g σ x := by
    show Γ ((0, x) - (-σ, 0)) = _
    rw [hΓ]; simp
  have cG : Continuous G := R.continuous.comp ((continuous_translate Γ).comp (by fun_prop))
  have hK : IsCompact ((fun x : Space => x 3) '' tsupport g) := hg.isCompact.image (by fun_prop)
  obtain ⟨F, hF, -⟩ := exists_integral (μ := volume) G cG fun k n =>
    (((schwartz_withSeminorms ℂ Space ℂ).continuous_seminorm (k, n)).comp cG).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun σ hσ => by
        have : G σ = 0 := by
          ext x; rw [hG, kern, image_eq_zero_of_notMem_tsupport (fun hx => hσ ⟨_, hx, put_three _ _⟩)]; simp
        simp only [Function.comp_apply, this, map_zero])
  refine ⟨F, ⟨Γ.integrable.congr (Eventually.of_forall hΓ), fun x => ?_⟩⟩
  rw [hF]; simp only [hG]

variable {p : 𝓢(ℝ, ℂ)} {c : ℝ} {g G g' G' : Test}

/-- The slide commutes with dilations. -/
theorem IsSlide.dilate {s : ℝ} (hs : 0 < s) (h : IsSlide p c g G) (hg : ∀ x, g' (s • x) = g x) (hG : ∀ x, G' (s • x) = G x)
    (hi : Integrable fun q : ℝ × Space => kern p (s * c) g' q.1 q.2) : IsSlide p (s * c) g' G' := by
  refine ⟨hi, fun y => ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x, y = s • x := ⟨s⁻¹ • y, by rw [smul_inv_smul₀ hs.ne']⟩
  have e1 (σ : ℝ) : kern p (s * c) g' (s * σ) (s • x) = (s⁻¹ : ℝ) • kern p c g σ x := by
    simp only [kern, put_smul, hg, ← mul_sub, abs_mul, abs_of_pos hs, mul_inv, PiLp.smul_apply, smul_eq_mul, real_smul]
    rw [show s⁻¹ * (c - σ)⁻¹ * (s * x 3) = (c - σ)⁻¹ * x 3 by field_simp]
    push_cast; ring
  have e2 := Measure.integral_comp_mul_left (fun σ => kern p (s * c) g' σ (s • x)) s
  simp only [e1, integral_smul] at e2
  rw [hG, h.eq, abs_of_pos (inv_pos.mpr hs)] at *
  exact smul_right_injective ℂ (inv_pos.mpr hs).ne' e2

/-- The exchange of `σ` and the time of `x` preserves the volume. -/
theorem measurePreserving_exchange : MeasurePreserving (fun q : ℝ × Space => (q.2 3, put q.2 q.1)) := by
  let J : ℝ × Space →ₗ[ℝ] ℝ × Space :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).comp (ContinuousLinearMap.snd ℝ ℝ Space)).prod putL).toLinearMap
  have hJ : J ∘ₗ J = LinearMap.id := by
    ext q <;> simp [J, put]
  have d : LinearMap.det J * LinearMap.det J = 1 := by rw [← LinearMap.det_comp, hJ, LinearMap.det_id]
  have d1 : |(LinearMap.det J)⁻¹| = 1 := by
    rcases mul_self_eq_one_iff.mp d with h | h <;> simp [h]
  refine ⟨by unfold put; fun_prop, ?_⟩
  have := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure (ℝ × Space))) (f := J) (by
    intro h; simp [h] at d)
  rw [d1, ENNReal.ofReal_one, one_smul] at this
  exact this

/-- The integral of the slide against a bounded continuous function. -/
theorem IsSlide.integral_mul (h : IsSlide p c g G) {Φ : Space → ℂ} (hΦ : Continuous Φ) {M : ℝ} (hb : ∀ x, ‖Φ x‖ ≤ M) :
    ∫ b, G b * Φ b = ∫ y : Space, g y * ∫ t : ℝ, ((|c - y 3|⁻¹ : ℝ) * p ((c - y 3)⁻¹ * t)) * Φ (put y t) := by
  have i1 : Integrable fun q : ℝ × Space => kern p c g q.1 q.2 * Φ q.2 :=
    h.integrable.mul_bdd (c := M) (hΦ.comp continuous_snd).aestronglyMeasurable (Eventually.of_forall fun q => hb _)
  have hm := measurePreserving_exchange
  have i2 := hm.integrable_comp_of_integrable i1
  have e1 (q : ℝ × Space) : kern p c g (q.2 3) (put q.2 q.1) * Φ (put q.2 q.1) =
      g q.2 * (((|c - q.2 3|⁻¹ : ℝ) * p ((c - q.2 3)⁻¹ * q.1)) * Φ (put q.2 q.1)) := by
    simp only [kern, put_put, put_self, put_three]; ring
  calc ∫ b, G b * Φ b = ∫ b, ∫ σ, kern p c g σ b * Φ b := by simp only [h.eq, integral_mul_const]
    _ = ∫ q : ℝ × Space, kern p c g q.1 q.2 * Φ q.2 := (integral_prod_symm _ i1).symm
    _ = ∫ q : ℝ × Space, kern p c g (q.2 3) (put q.2 q.1) * Φ (put q.2 q.1) := by
      have hJ : MeasurableEmbedding fun q : ℝ × Space => (q.2 3, put q.2 q.1) := by
        refine Topology.IsClosedEmbedding.measurableEmbedding ?_
        refine (Homeomorph.mk ⟨_, fun q : ℝ × Space => (q.2 3, put q.2 q.1), fun q => ?_, fun q => ?_⟩ ?_ ?_).isClosedEmbedding
        · simp
        · simp
        · unfold put; fun_prop
        · unfold put; fun_prop
      exact (hm.integral_comp hJ (fun q : ℝ × Space => kern p c g q.1 q.2 * Φ q.2)).symm
    _ = ∫ y : Space, ∫ t : ℝ, kern p c g (y 3) (put y t) * Φ (put y t) := integral_prod_symm _ i2
    _ = _ := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun t => e1 (t, y))

end
end TargetReconstruction.Scaling
