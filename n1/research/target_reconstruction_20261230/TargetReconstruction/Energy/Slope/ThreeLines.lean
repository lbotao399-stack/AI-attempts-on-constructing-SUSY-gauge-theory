import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Three lines on an interval of twice the length

Port to Lean 4.32 of the first part of `n1/research/reconstruction_leaves_20261230/Recon/Proof/OnePoint.lean` (Lean 4.19, on main).
-/

namespace TargetReconstruction.Energy.Slope
noncomputable section
open Set Filter Complex
open scoped Topology

theorem exists_cosh {c : ℝ} (h1 : 1 ≤ c) (h2 : c ≤ 2) : ∃ u : ℝ, 0 ≤ u ∧ Real.cosh u = c := by
  have e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have e2 : (2 : ℝ) ≤ Real.cosh 2 := by
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      have := Real.exp_add 1 1
      rw [one_add_one_eq_two] at this
      rw [this]; nlinarith
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-2 : ℝ)]
  obtain ⟨u, hu, e⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2) Real.continuous_cosh.continuousOn
    (show c ∈ Icc (Real.cosh 0) (Real.cosh 2) from ⟨by simpa using h1, h2.trans e2⟩)
  exact ⟨u, hu.1, e⟩

theorem norm_cosh_le (z : ℂ) : ‖Complex.cosh z‖ ≤ Real.cosh z.re := by
  rw [Complex.cosh, Real.cosh_eq, norm_div, Complex.norm_ofNat]
  gcongr
  refine (norm_add_le _ _).trans ?_
  simp [Complex.norm_exp]

/-- Three lines on the image of a strip under `cosh`: a bound on a real interval gives the geometric mean of the two bounds on the interval of twice the length. -/
theorem three_lines {D : ℂ → ℂ} {R m r b B : ℝ} (hD : DifferentiableOn ℂ D (Metric.ball 0 R)) (hr : 0 < r) (hm : 0 ≤ m) (hmr : m + r ≤ R / 8) (hr' : r ≤ R / 16)
    (hb : 0 ≤ b) (hbB : b ≤ B) (bound : ∀ z ∈ Metric.ball (0 : ℂ) R, ‖D z‖ ≤ B) (small : ∀ y : ℝ, |y - m| ≤ r → ‖D y‖ ≤ b)
    {x : ℝ} (hx : |x - m| ≤ 2 * r) : ‖D x‖ ≤ b ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) := by
  have mean : b ≤ b ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) := by
    calc b = b ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) := by rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hb]
      _ ≤ _ := by gcongr
  by_cases h1 : |x - m| ≤ r
  · exact (small x h1).trans mean
  push Not at h1
  -- the sign of `x - m`
  obtain ⟨σ, hσ, hσx⟩ : ∃ σ : ℝ, |σ| = 1 ∧ x - m = σ * |x - m| := by
    rcases le_total 0 (x - m) with h | h
    · exact ⟨1, by simp, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, by simp, by rw [abs_of_nonpos h]; ring⟩
  obtain ⟨u, hu0, hu⟩ := exists_cosh (c := |x - m| / r) ((one_le_div hr).2 h1.le) ((div_le_iff₀ hr).2 hx)
  have cosh2 : Real.cosh (2 * u) ≤ 7 := by
    rw [Real.cosh_two_mul, Real.sinh_sq, hu]
    have : |x - m| / r ≤ 2 := (div_le_iff₀ hr).2 hx
    have : 0 ≤ |x - m| / r := by positivity
    nlinarith
  let g : ℂ → ℂ := fun ζ => (m : ℂ) + (σ * r : ℝ) * Complex.cosh (((2 * u : ℝ) : ℂ) * ζ)
  have g_mem : ∀ ζ ∈ HadamardThreeLines.verticalClosedStrip 0 1, g ζ ∈ Metric.ball (0 : ℂ) R := by
    intro ζ hζ
    have hζ' : ζ.re ∈ Icc (0 : ℝ) 1 := hζ
    rw [mem_ball_zero_iff]
    have c1 : ‖Complex.cosh (((2 * u : ℝ) : ℂ) * ζ)‖ ≤ 7 := by
      refine (norm_cosh_le _).trans (le_trans ?_ cosh2)
      rw [Complex.re_ofReal_mul]
      refine Real.cosh_le_cosh.2 ?_
      rw [abs_of_nonneg (by have := hζ'.1; positivity), abs_of_nonneg (by positivity)]
      nlinarith [hζ'.2]
    calc ‖g ζ‖ ≤ ‖(m : ℂ)‖ + ‖((σ * r : ℝ) : ℂ)‖ * ‖Complex.cosh (((2 * u : ℝ) : ℂ) * ζ)‖ := (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ m + r * 7 := by
        rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, hσ, one_mul, abs_of_nonneg hm, abs_of_pos hr]
        gcongr
      _ < R := by linarith
  have g_diff : Differentiable ℂ g := by fun_prop
  have closed : closure (HadamardThreeLines.verticalStrip 0 1) = HadamardThreeLines.verticalClosedStrip 0 1 := by
    rw [HadamardThreeLines.verticalStrip, HadamardThreeLines.verticalClosedStrip, ← closure_Ioo zero_ne_one, ← Complex.closure_preimage_re]
  have cd : DiffContOnCl ℂ (D ∘ g) (HadamardThreeLines.verticalStrip 0 1) := by
    have : DifferentiableOn ℂ (D ∘ g) (HadamardThreeLines.verticalClosedStrip 0 1) := hD.comp g_diff.differentiableOn g_mem
    exact DifferentiableOn.diffContOnCl (by rwa [closed])
  have key := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' (D ∘ g) (z := (1 / 2 : ℂ)) (a := b) (b := B)
    (by constructor <;> norm_num) cd
    ⟨B, by rintro _ ⟨ζ, hζ, rfl⟩; exact bound _ (g_mem ζ hζ)⟩ ?_ (fun ζ hζ => bound _ (g_mem ζ (by
      have : ζ.re = 1 := hζ
      constructor <;> simp [this])))
  · have half : g (1 / 2 : ℂ) = (x : ℂ) := by
      simp only [g]
      rw [show ((2 * u : ℝ) : ℂ) * (1 / 2) = (u : ℂ) by push_cast; ring, ← Complex.ofReal_cosh, hu, ← Complex.ofReal_mul, ← Complex.ofReal_add]
      congr 1
      rw [mul_assoc, mul_div_cancel₀ _ hr.ne', ← hσx]; ring
    simp only [Function.comp_apply, half] at key
    norm_num at key ⊢
    exact key
  · intro ζ hζ
    have e0 : ζ.re = 0 := hζ
    have e1 : ζ = (ζ.im : ℂ) * I := by apply Complex.ext <;> simp [e0]
    have e2 : g ζ = ((m + σ * r * Real.cos (2 * u * ζ.im) : ℝ) : ℂ) := by
      simp only [g]
      rw [e1, show ((2 * u : ℝ) : ℂ) * ((ζ.im : ℂ) * I) = ((2 * u * ζ.im : ℝ) : ℂ) * I by push_cast; ring, Complex.cosh_mul_I]
      push_cast; simp
    simp only [Function.comp_apply, e2]
    refine small _ ?_
    rw [add_sub_cancel_left, abs_mul, abs_mul, hσ, one_mul, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (Real.abs_cos_le_one _)

theorem exists_pos_le {f : ℕ → ℝ} (pos : ∀ n, 0 < f n) (n₀ : ℕ) : ∃ c > 0, ∀ n < n₀, c ≤ f n := by
  induction n₀ with
  | zero => exact ⟨1, one_pos, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
  | succ k ih =>
    obtain ⟨c, hc, H⟩ := ih
    refine ⟨min c (f k), lt_min hc (pos k), fun n hn => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h | h
    · exact (min_le_left _ _).trans (H n h)
    · exact h ▸ min_le_right _ _

end
end TargetReconstruction.Energy.Slope
