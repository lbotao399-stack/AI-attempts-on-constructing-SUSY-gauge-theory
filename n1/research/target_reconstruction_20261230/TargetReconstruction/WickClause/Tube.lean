import TargetReconstruction.Statements
import TargetReconstruction.WickClause.HalfPlane

/-!
# Boundary uniqueness on the tube

A holomorphic function on `Paper.tube k` whose boundary value along `Paper.shifted` vanishes on products of test functions with compact support is zero.
-/

namespace TargetReconstruction.Wick
open Complex MeasureTheory Filter Set Paper
open scoped Topology SchwartzMap
noncomputable section

variable {k : ℕ}

/-! ## The tube is open and convex -/

/-- The open backward cone. -/
def cone : Set (Fin 4 → ℝ) := {v | v 3 < 0 ∧ 0 < lorentzForm v v}

theorem form_eq (v : Fin 4 → ℝ) : lorentzForm v v = v 3^2 - v 0^2 - v 1^2 - v 2^2 := by
  simp [lorentzForm, metric, Fin.sum_univ_four]; ring

theorem convex_cone : Convex ℝ cone := by
  rintro v ⟨v3, hv⟩ w ⟨w3, hw⟩ a b a0 b0 ab
  rw [form_eq] at hv hw
  refine ⟨?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases a0.eq_or_lt with h | h
    · have : b = 1 := by linarith
      subst this; subst h; linarith
    · nlinarith
  rw [form_eq]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have vw : 0 < v 3 * w 3 := mul_pos_of_neg_of_neg v3 w3
  have cs : (v 0 * w 0 + v 1 * w 1 + v 2 * w 2)^2 ≤ (v 0^2 + v 1^2 + v 2^2) * (w 0^2 + w 1^2 + w 2^2) := by
    nlinarith [sq_nonneg (v 0 * w 1 - v 1 * w 0), sq_nonneg (v 0 * w 2 - v 2 * w 0), sq_nonneg (v 1 * w 2 - v 2 * w 1)]
  have lt : (v 0^2 + v 1^2 + v 2^2) * (w 0^2 + w 1^2 + w 2^2) < v 3^2 * w 3^2 := by
    have p : 0 < v 3^2 := sq_pos_iff.mpr v3.ne
    have q : 0 ≤ w 0^2 + w 1^2 + w 2^2 := by positivity
    calc _ ≤ v 3^2 * (w 0^2 + w 1^2 + w 2^2) := mul_le_mul_of_nonneg_right (by linarith) q
      _ < _ := mul_lt_mul_of_pos_left (by linarith) p
  have m : v 0 * w 0 + v 1 * w 1 + v 2 * w 2 < v 3 * w 3 := by
    refine lt_of_pow_lt_pow_left₀ 2 vw.le (cs.trans_lt ?_)
    rw [mul_pow]; exact lt
  have e : (a * v 3 + b * w 3)^2 - (a * v 0 + b * w 0)^2 - (a * v 1 + b * w 1)^2 - (a * v 2 + b * w 2)^2 =
      a^2 * (v 3^2 - v 0^2 - v 1^2 - v 2^2) + b^2 * (w 3^2 - w 0^2 - w 1^2 - w 2^2) +
      2 * (a * b) * (v 3 * w 3 - (v 0 * w 0 + v 1 * w 1 + v 2 * w 2)) := by ring
  rw [e]
  have t3 : 0 ≤ 2 * (a * b) * (v 3 * w 3 - (v 0 * w 0 + v 1 * w 1 + v 2 * w 2)) :=
    mul_nonneg (by positivity) (by linarith)
  rcases a0.eq_or_lt with h | h
  · have : b = 1 := by linarith
    subst this; subst h; linarith
  · have := mul_pos (pow_pos h 2) hv
    have := mul_nonneg (sq_nonneg b) hw.le
    linarith

theorem mem_tube {z : Fin k → Fin 4 → ℂ} : z ∈ tube k ↔ ∀ i j, i < j → (fun μ => (z i μ - z j μ).im) ∈ cone := Iff.rfl

theorem convex_tube : Convex ℝ (tube k) := by
  intro z hz w hw a b a0 b0 ab
  refine mem_tube.mpr fun i j ij => ?_
  have h := convex_cone (mem_tube.mp hz i j ij) (mem_tube.mp hw i j ij) a0 b0 ab
  have e : (fun μ => ((a • z + b • w) i μ - (a • z + b • w) j μ).im) =
      a • (fun μ => (z i μ - z j μ).im) + b • (fun μ => (w i μ - w j μ).im) := by
    funext μ; simp; ring
  rw [e]; exact h

theorem isOpen_cone : IsOpen cone := by
  unfold cone lorentzForm
  refine IsOpen.and (isOpen_lt ?_ continuous_const) (isOpen_lt continuous_const ?_) <;> fun_prop

theorem isOpen_tube : IsOpen (tube k) := by
  have : tube k = ⋂ i, ⋂ j, ⋂ _ : i < j, (fun (z : Fin k → Fin 4 → ℂ) μ => (z i μ - z j μ).im) ⁻¹' cone := by
    ext z; simp only [mem_iInter, mem_preimage, mem_tube]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
    isOpen_cone.preimage (by fun_prop)

/-- A point is in the tube if the differences of its imaginary parts are purely in time, and negative. -/
theorem mem_tube_of_time {z : Fin k → Fin 4 → ℂ} (h : ∀ i j, i < j → (z i 3 - z j 3).im < 0)
    (h' : ∀ i j μ, μ ≠ 3 → (z i μ - z j μ).im = 0) : z ∈ tube k := by
  intro i j ij
  refine ⟨h i j ij, ?_⟩
  rw [form_eq, h' i j 0 (by decide), h' i j 1 (by decide), h' i j 2 (by decide)]
  have : 0 < (z i 3 - z j 3).im^2 := sq_pos_iff.mpr (h i j ij).ne
  simpa using this

/-! ## The line of `shifted` -/

/-- The point `x` moved by the complex time `ζ (k - j)` at the place `j`. -/
def line (x : Fin k → Space) (ζ : ℂ) : Fin k → Fin 4 → ℂ := fun j μ => x j μ + if μ = 3 then ζ * ((k:ℂ) - (j.val:ℂ)) else 0

/-- The real direction of the line. -/
def dir (k : ℕ) : Fin k → Space := fun j => ((k:ℝ) - (j.val:ℝ)) • EuclideanSpace.single 3 1

theorem line_mem (x : Fin k → Space) {ζ : ℂ} (h : ζ ∈ lower) : line x ζ ∈ tube k := by
  have h : ζ.im < 0 := h
  refine mem_tube_of_time (fun i j ij => ?_) fun i j μ hμ => by simp [line, hμ]
  have e : (line x ζ i 3 - line x ζ j 3).im = ζ.im * ((j.val:ℝ) - (i.val:ℝ)) := by
    simp [line]; ring
  have c : (i.val:ℝ) < j.val := by exact_mod_cast ij
  rw [e]; exact mul_neg_of_neg_of_pos h (by linarith)

theorem line_shifted (x : Fin k → Space) (t ε : ℝ) : line x (t - ε * I) = shifted ε (x + t • dir k) := by
  funext j μ
  by_cases h : μ = 3
  · subst h; simp [line, shifted, dir]; ring
  · simp [line, shifted, dir, h]

theorem shifted_mem (x : Fin k → Space) {ε : ℝ} (h : 0 < ε) : shifted ε x ∈ tube k := by
  have := line_mem x (sub_mem_lower 0 h)
  rw [line_shifted] at this; simpa using this

theorem continuous_shifted (ε : ℝ) : Continuous (shifted (k:=k) ε) := by
  unfold shifted; fun_prop

/-! ## Products of test functions -/

/-- The product of test functions with compact support vanishes outside a compact set. -/
theorem prod_eq_zero (h : Fin k → Test) {x : Fin k → Space} (hx : x ∉ Set.pi univ fun j => tsupport (h j)) : ∏ j, h j (x j) = 0 := by
  simp only [mem_univ_pi, not_forall] at hx
  obtain ⟨j, hj⟩ := hx
  exact Finset.prod_eq_zero (Finset.mem_univ j) (image_eq_zero_of_notMem_tsupport hj)

theorem isCompact_supports {h : Fin k → Test} (hc : ∀ j, HasCompactSupport (h j)) :
    IsCompact (Set.pi univ fun j => tsupport (h j)) := isCompact_univ_pi hc

theorem continuous_prod (h : Fin k → Test) : Continuous fun x : Fin k → Space => ∏ j, h j (x j) :=
  continuous_finsetProd _ fun j _ => (h j).continuous.comp (continuous_apply j)

/-- A continuous function that is orthogonal to all products of test functions with compact support is zero. -/
theorem eq_zero_of_products {Φ : (Fin k → Space) → ℂ} (hΦ : Continuous Φ)
    (h : ∀ h : Fin k → Test, (∀ j, HasCompactSupport (h j)) → ∫ x, (∏ j, h j (x j)) * Φ x = 0) : ∀ x, Φ x = 0 := by
  intro x₀
  by_contra hne
  have n0 : 0 < ‖Φ x₀‖ := norm_pos_iff.mpr hne
  obtain ⟨r, r0, hr⟩ := Metric.continuousAt_iff.mp hΦ.continuousAt (‖Φ x₀‖/2) (half_pos n0)
  let b : ∀ j, ContDiffBump (x₀ j) := fun j => ⟨r/4, r/2, by positivity, by linarith⟩
  let f : ∀ j, Space → ℝ := fun j => (b j).normed volume
  have fs : ∀ j, HasCompactSupport (f j) := fun j => (b j).hasCompactSupport_normed
  let g : Fin k → Test := fun j => HasCompactSupport.toSchwartzMap (f := fun x => ((f j x : ℝ) : ℂ))
    ((fs j).comp_left (g := fun t : ℝ => (t:ℂ)) ofReal_zero) (ofRealCLM.contDiff.comp (b j).contDiff_normed)
  have ge : ∀ j x, g j x = (f j x : ℝ) := fun j x => rfl
  have gc : ∀ j, HasCompactSupport (g j) := fun j => (fs j).comp_left (g := fun t : ℝ => (t:ℂ)) ofReal_zero
  have pe : ∀ x : Fin k → Space, ∏ j, g j (x j) = ((∏ j, f j (x j) : ℝ) : ℂ) := fun x => by simp only [ge]; push_cast; rfl
  have int : ∀ Ψ : (Fin k → Space) → ℂ, Continuous Ψ → Integrable fun x => (∏ j, g j (x j)) * Ψ x := fun Ψ c =>
    ((continuous_prod g).mul c).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_supports gc) fun x hx => by simp only [Pi.mul_apply, prod_eq_zero g hx, zero_mul])
  have one : ∫ x : Fin k → Space, ∏ j, f j (x j) = 1 := by
    rw [integral_fintype_prod_volume_eq_prod]
    exact Finset.prod_eq_one fun j _ => (b j).integral_normed
  have f0 : ∀ x : Fin k → Space, 0 ≤ ∏ j, f j (x j) := fun x => Finset.prod_nonneg fun j _ => (b j).nonneg_normed _
  have fi : Integrable fun x : Fin k → Space => ∏ j, f j (x j) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [one]; exact one_ne_zero
  have e : ∫ x, (∏ j, g j (x j)) * (Φ x₀ - Φ x) = Φ x₀ := by
    have : ∀ x, (∏ j, g j (x j)) * (Φ x₀ - Φ x) = (∏ j, g j (x j)) * Φ x₀ - (∏ j, g j (x j)) * Φ x := fun x => by ring
    simp only [this]
    rw [integral_sub (int _ continuous_const) (int _ hΦ), h g gc, sub_zero, integral_mul_const]
    simp only [pe]
    have c : ∫ x : Fin k → Space, ((∏ j, f j (x j) : ℝ) : ℂ) = ((∫ x : Fin k → Space, ∏ j, f j (x j) : ℝ) : ℂ) := integral_ofReal
    rw [c, one]; simp
  have le : ‖∫ x, (∏ j, g j (x j)) * (Φ x₀ - Φ x)‖ ≤ ∫ x : Fin k → Space, (∏ j, f j (x j)) * (‖Φ x₀‖/2) := by
    refine norm_integral_le_of_norm_le (fi.mul_const _) (Eventually.of_forall fun x => ?_)
    rw [norm_mul, pe, norm_real, Real.norm_of_nonneg (f0 x)]
    by_cases hx : ∏ j, f j (x j) = 0
    · simp [hx]
    refine mul_le_mul_of_nonneg_left ?_ (f0 x)
    have d : dist x x₀ < r := by
      refine (dist_pi_lt_iff r0).mpr fun j => ?_
      have m : x j ∈ Function.support (f j) := fun z => hx (Finset.prod_eq_zero (Finset.mem_univ j) z)
      rw [(b j).support_normed_eq] at m
      exact (Metric.mem_ball.mp m).trans (half_lt_self r0)
    have := hr d
    rw [dist_eq_norm, norm_sub_rev] at this
    exact this.le
  rw [e, integral_mul_const, one] at le
  linarith

/-! ## Uniqueness -/

variable {W : (Fin k → Fin 4 → ℂ) → ℂ}

/-- The integrals against the tests vanish at each distance from the boundary. -/
theorem smeared_zero (hW : DifferentiableOn ℂ W (tube k))
    (hb : ∀ h : Fin k → Test, (∀ j, HasCompactSupport (h j)) →
      Tendsto (fun ε => ∫ x : Fin k → Space, (∏ j, h j (x j)) * W (shifted ε x)) (𝓝[>] 0) (𝓝 0))
    (h : Fin k → Test) (hc : ∀ j, HasCompactSupport (h j)) {ε : ℝ} (ε0 : 0 < ε) :
    ∫ x : Fin k → Space, (∏ j, h j (x j)) * W (shifted ε x) = 0 := by
  set K : Set (Fin k → Space) := Set.pi univ fun j => tsupport (h j)
  let g : ℂ → ℂ := fun ζ => ∫ x in K, (∏ j, h j (x j)) * W (line x ζ)
  have ge : ∀ ζ, g ζ = ∫ x, (∏ j, h j (x j)) * W (line x ζ) := fun ζ =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [prod_eq_zero h hx, zero_mul]
  have hg : DifferentiableOn ℂ g lower := by
    refine differentiableOn_setIntegral (isCompact_supports hc) isOpen_lower
      (F := fun ζ x => (∏ j, h j (x j)) * W (line x ζ)) ?_ fun x _ => ?_
    · refine ((continuous_prod h).comp continuous_snd).continuousOn.mul ?_
      refine hW.continuousOn.comp (f := fun p : ℂ × (Fin k → Space) => line p.2 p.1) (Continuous.continuousOn ?_) fun p hp => line_mem _ hp.1
      refine continuous_pi fun j => continuous_pi fun μ => ?_
      unfold line; split_ifs <;> fun_prop
    · refine (differentiableOn_const _).mul (hW.comp (f := fun ζ => line x ζ) (Differentiable.differentiableOn ?_) fun ζ hζ => line_mem _ hζ)
      refine differentiable_pi.mpr fun j => differentiable_pi.mpr fun μ => ?_
      unfold line; split_ifs <;> fun_prop
  have h0 : ∀ t : ℝ, Tendsto (fun ε : ℝ => g (t - ε * I)) (𝓝[>] 0) (𝓝 0) := by
    intro t
    let h' : Fin k → Test := fun j => (h j).compSubConstCLM ℂ (t • dir k j)
    have hc' : ∀ j, HasCompactSupport (h' j) := fun j => (hc j).comp_homeomorph (Homeomorph.subRight (t • dir k j))
    refine (hb h' hc').congr fun δ => ?_
    rw [ge, ← integral_add_right_eq_self _ (t • dir k)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [line_shifted, h', SchwartzMap.compSubConstCLM_apply, Pi.add_apply, Pi.smul_apply, add_sub_cancel_right]
  have z := lower_zero hg h0 _ (sub_mem_lower 0 ε0)
  rw [ge] at z
  simpa only [line_shifted, zero_smul, add_zero] using z

/-- **Boundary uniqueness on the tube.** -/
theorem tube_zero (hW : DifferentiableOn ℂ W (tube k))
    (hb : ∀ h : Fin k → Test, (∀ j, HasCompactSupport (h j)) →
      Tendsto (fun ε => ∫ x : Fin k → Space, (∏ j, h j (x j)) * W (shifted ε x)) (𝓝[>] 0) (𝓝 0)) : ∀ z ∈ tube k, W z = 0 := by
  have base : ∀ x : Fin k → Space, W (shifted 1 x) = 0 :=
    eq_zero_of_products (hW.continuousOn.comp_continuous (continuous_shifted 1) fun x => shifted_mem x one_pos)
      fun h hc => smeared_zero hW hb h hc one_pos
  intro z hz
  let v : Fin k → Fin 4 → ℝ := fun j μ => (z j μ).im - (shifted 1 (0 : Fin k → Space) j μ).im
  let p : ℂ → Fin k → Fin 4 → ℂ := fun ζ j μ => (z j μ).re + shifted 1 (0 : Fin k → Space) j μ + ζ * v j μ
  have real : ∀ t : ℝ, p t = shifted 1 fun j => WithLp.toLp 2 fun μ => (z j μ).re + t * v j μ := by
    intro t; funext j μ
    simp only [p, shifted, Pi.zero_apply, PiLp.zero_apply]; push_cast; ring
  have pi : p I = z := by
    funext j μ
    apply Complex.ext
    · simp [p, shifted]; split_ifs <;> simp
    · simp only [p, v, add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re]; ring
  have dp : Differentiable ℂ p := differentiable_pi.mpr fun j => differentiable_pi.mpr fun μ => by fun_prop
  have cv : Convex ℝ (p ⁻¹' tube k) := by
    intro ζ hζ ξ hξ a b a0 b0 ab
    have h := convex_tube hζ hξ a0 b0 ab
    have e : p (a • ζ + b • ξ) = a • p ζ + b • p ξ := by
      funext j μ
      have ab' : (a:ℂ) + b = 1 := by exact_mod_cast ab
      simp only [p, Pi.add_apply, Pi.smul_apply, real_smul]
      linear_combination (-((z j μ).re + shifted 1 (0 : Fin k → Space) j μ)) * ab'
    rw [mem_preimage, e]; exact h
  have k := zero_of_real (isOpen_tube.preimage dp.continuous) cv.isPreconnected
    (by have := real 0; rw [ofReal_zero] at this; rw [mem_preimage, this]; exact shifted_mem _ one_pos)
    (φ := fun ζ => W (p ζ)) (hW.comp dp.differentiableOn fun ζ hζ => hζ) (fun t => by simp only [real]; exact base _)
    I (by rw [mem_preimage, pi]; exact hz)
  simpa only [pi] using k

end
end TargetReconstruction.Wick
