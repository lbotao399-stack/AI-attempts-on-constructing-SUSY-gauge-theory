import YM.Next.STATIONARY.OneLoop.MomentumIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The Euclidean Lipschitz bound on the October momentum weight

Independent proof by OpenAI Codex. Uses the original definitions of
`shadeK`, `pebWeight` and `Gaia` in the October Yang–Mills submission
at `b379615f559643d30b49fb2e05e1efb83d755fc8`.
-/
set_option autoImplicit false
noncomputable section
namespace YM.OctoberShell
open Lattice Exterior Bloch Laurent Stationary Finset
open scoped BigOperators ComplexConjugate

private theorem chord_le (x z : Gaia) (i : Axis) :
    ‖Exterior.q (axes (exileE x)) i - Exterior.q (axes (exileE z)) i‖ ≤ |(x-z) i| := by
  rw [q_seat (axes_real (exileE z)) i, norm_mul,
    mode_real _ (step i) (axes_real (exileE z)), one_mul]
  change ‖Complex.exp (Complex.I * ((x i : ℂ) - (z i : ℂ))) - 1‖ ≤ |x i - z i|
  simpa only [Complex.ofReal_sub, Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := x i - z i))

private theorem shade_step (x z : Gaia) :
    shadeK (axes (exileE x)) ≤ shadeK (axes (exileE z)) + ‖x-z‖ := by
  let u := Exterior.q (axes (exileE x))
  let v := Exterior.q (axes (exileE z))
  have diff : slug (u-v) ≤ ‖x-z‖ := by
    apply (pow_le_pow_iff_left₀ (slug_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp
    rw [slug_sq, ← geode_sum (x-z)]
    apply sum_le_sum
    intro i _
    calc
      ‖(u-v) i‖^2 ≤ |(x-z) i|^2 := pow_le_pow_left₀ (norm_nonneg _) (chord_le x z i) 2
      _ = ((x-z) i)^2 := sq_abs _
  change slug u ≤ slug v + ‖x-z‖
  calc
    slug u = slug ((u-v)+v) := by rw [sub_add_cancel]
    _ ≤ slug (u-v) + slug v := slug_plus _ _
    _ ≤ slug v + ‖x-z‖ := by linarith

private theorem sqrt_step {a b d y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (h : a ≤ b+d) : Real.sqrt (a^2+y^2) ≤ Real.sqrt (b^2+y^2)+d := by
  have lower : b ≤ Real.sqrt (b^2+y^2) := by
    calc
      b = Real.sqrt (b^2) := (Real.sqrt_sq hb).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by linarith [sq_nonneg y])
  apply (Real.sqrt_le_iff).2
  refine ⟨by positivity, ?_⟩
  nlinarith [pow_le_pow_left₀ ha h 2,
    Real.sq_sqrt (show 0 ≤ b^2+y^2 by positivity), mul_nonneg hd (sub_nonneg.mpr lower)]

/-- The original infrared-regularized weight is one-Lipschitz in the real
Euclidean loop coordinates. The statement also holds at zero regulator. -/
theorem torus_weight_lipschitz (x z : Gaia) (y : ℝ) :
    |Real.sqrt (pebWeight (axes (exileE x)) y) -
      Real.sqrt (pebWeight (axes (exileE z)) y)| ≤ ‖x-z‖ := by
  have step (u v : Gaia) :
      Real.sqrt (pebWeight (axes (exileE u)) y) ≤
        Real.sqrt (pebWeight (axes (exileE v)) y) + ‖u-v‖ :=
    sqrt_step (slug_nonneg _) (slug_nonneg _) (norm_nonneg _) (shade_step u v)
  have forward := step x z
  have reverse := step z x
  rw [norm_sub_rev z x] at reverse
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Comparison on an external axial shift or a centered grid cell of radius
at most K times the positive regulator. -/
theorem torus_weight_comparable (x z : Gaia) {y K : ℝ} (hy : 0 ≤ y) (hK : 0 ≤ K)
    (h : ‖x-z‖ ≤ K*y) :
    Real.sqrt (pebWeight (axes (exileE x)) y) ≤
      (1+K) * Real.sqrt (pebWeight (axes (exileE z)) y) := by
  have lower : y ≤ Real.sqrt (pebWeight (axes (exileE z)) y) := by
    calc
      y = Real.sqrt (y^2) := (Real.sqrt_sq hy).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by unfold pebWeight; linarith [sq_nonneg (shadeK (axes (exileE z)))])
  have upper := (abs_le.mp (torus_weight_lipschitz x z y)).2
  nlinarith [mul_le_mul_of_nonneg_left lower hK]

#print axioms torus_weight_lipschitz
#print axioms torus_weight_comparable
end YM.OctoberShell
