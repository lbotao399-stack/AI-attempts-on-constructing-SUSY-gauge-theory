import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith

/-! Quantitative tests used in microscopic.md and reduction.md.
The results separate the analytic input from the norm argument. -/

namespace CompactGauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Recover a real row coefficient from a nondegenerate reflected test.
The other charge need not be a single eigenspace of the continuous circle.
The hypotheses use strength m and errors c/m and d/m. -/
theorem reflected_coefficient (p error row : E) (y m c d : ℝ)
    (hm : 0 < m) (hp : m ≤ ‖p‖)
    (decomp : row = y • p + error)
    (he : m * ‖error‖ ≤ c) (hr : m * ‖row‖ ≤ d) :
    |y| * m^2 ≤ c + d := by
  have hy : y • p = row - error := by rw [decomp, add_sub_cancel_right]
  have normBound : |y| * m ≤ ‖row‖ + ‖error‖ := by
    calc
      _ ≤ |y| * ‖p‖ := mul_le_mul_of_nonneg_left hp (abs_nonneg y)
      _ = ‖y • p‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = ‖row - error‖ := by rw [hy]
      _ ≤ _ := norm_sub_le row error
  linarith only [mul_le_mul_of_nonneg_left normBound hm.le, he, hr]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An incident contact vector in a fixed complement with an injective
test matrix. The defect is allowed to grow linearly in the unknown. -/
theorem incident_absorption (P : E →ₗ[ℝ] F) (v : E) (Y : F) (d ε : ℝ)
    (hd : 0 < d) (injectiveBound : ∀ x, d * ‖x‖ ≤ ‖P x‖)
    (small : 2 * ε ≤ d) (error : ‖Y - P v‖ ≤ ε * (1 + ‖v‖)) :
    ‖v‖ ≤ 2 * (‖Y‖ + ε) / d := by
  have bound : ‖P v‖ ≤ ‖Y‖ + ‖Y - P v‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le Y (Y - P v)
  apply (le_div_iff₀ hd).2
  linarith only [injectiveBound v, error, bound,
    mul_le_mul_of_nonneg_right small (norm_nonneg v)]

/-- Eliminate the other current using one measured linear combination.
Only the test on v needs a lower bound. The inverse multiplier r can be
chosen as the coefficient difference divided by the gauge-corrected pivot. -/
theorem trace_elimination (u v : E) (p q a b r m δ : ℝ)
    (pivot : r * p = a) (lower : m ≤ ‖v‖)
    (eqn : ‖p • u + q • v‖ ≤ δ) (compare : ‖a • u + b • v‖ ≤ δ) :
    |b - r*q| * m ≤ (1 + |r|) * δ := by
  have ident : (b - r*q) • v = a • u + b • v - r • (p • u + q • v) := by
    rw [smul_add, smul_smul, pivot, smul_smul, sub_smul, add_sub_add_left_eq_sub]
  calc
    _ ≤ |b - r*q| * ‖v‖ := mul_le_mul_of_nonneg_left lower (abs_nonneg _)
    _ = ‖(b - r*q) • v‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ = _ := congrArg norm ident
    _ ≤ ‖a • u + b • v‖ + ‖r • (p • u + q • v)‖ := norm_sub_le _ _
    _ = ‖a • u + b • v‖ + |r| * ‖p • u + q • v‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ δ + |r| * δ := add_le_add compare (mul_le_mul_of_nonneg_left eqn (abs_nonneg _))
    _ = _ := by rw [add_mul, one_mul]

/-- Split a finite parameter space using a test of the first summand
and a vanishing upper bound on the second. No inverse norm is assumed
for the combined matrix. The measured vector can have any dimension. -/
theorem split_detected [FiniteDimensional ℝ E]
    (A B : E →ₗ[ℝ] E) (T : E →ₗ[ℝ] F) (m δ : ℝ)
    (joint : ∀ x, A x = 0 → B x = 0 → x = 0)
    (lower : ∀ x, m * ‖A x‖ ≤ ‖T (A x)‖)
    (upper : ∀ x, ‖T (B x)‖ ≤ δ * ‖B x‖)
    (hm : 0 < m) (hd : 0 ≤ δ) (small : 2 * δ ≤ m) (z : E) :
    (∃! x, A x + B x = z) ∧
      ∀ x, A x + B x = z → m * ‖A x‖ ≤ 2 * (‖T z‖ + δ * ‖z‖) := by
  have bound (x : E) :
      m * ‖A x‖ ≤ 2 * (‖T (A x + B x)‖ + δ * ‖A x + B x‖) := by
    have tri : ‖T (A x)‖ ≤ ‖T (A x + B x)‖ + ‖T (B x)‖ := by
      simpa only [map_add, add_sub_cancel_right] using
        norm_sub_le (T (A x + B x)) (T (B x))
    have tri' : ‖B x‖ ≤ ‖A x + B x‖ + ‖A x‖ := by
      simpa only [add_sub_cancel_left] using norm_sub_le (A x + B x) (A x)
    linarith only [lower x, tri, upper x, mul_le_mul_of_nonneg_left tri' hd,
      mul_le_mul_of_nonneg_right small (norm_nonneg (A x))]
  have inj : Function.Injective (A + B) := by
    intro x y h
    apply sub_eq_zero.mp
    have hxy : A (x-y) + B (x-y) = 0 := by
      change (A + B) (x-y) = 0
      rw [map_sub, h, sub_self]
    have ha : A (x-y) = 0 := by
      have k := bound (x-y)
      rw [hxy, map_zero, norm_zero, norm_zero, mul_zero, add_zero, mul_zero] at k
      exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right k hm)
    rw [ha, zero_add] at hxy
    exact joint _ ha hxy
  obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.mp inj z
  refine ⟨⟨x, hx, fun y hy => inj (hy.trans hx.symm)⟩, ?_⟩
  intro y hy
  exact hy ▸ bound y

end CompactGauge
