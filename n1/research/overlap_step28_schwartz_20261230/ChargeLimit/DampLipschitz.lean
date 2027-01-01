import ChargeLimit.ChartUniform

/-! An unnormalized Euclidean contraction estimate uses only the two established Hessian bounds. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Bounds
variable (L : Bounds c) {X Y Z : Field N}

lemma dual (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) (Y Z : Field N)
    (he : sq Z = hessian (action c s) X Y Z) :
    sq Z ≤ L.C ^ 2 * sq Y := by
  have h := L.upper hs hx (L.C • Y) Z
  rw [map_smul,smul_apply,smul_eq_mul,← he,abs_of_nonneg (mul_nonneg L.C_pos.le (nonneg Z)),
    sq_smul] at h
  apply le_of_mul_le_mul_left _ L.C_pos
  linarith

theorem lipschitz (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) (hy : ‖Y‖ ≤ L.radius) :
    sq (grad c s X - grad c s Y) ≤ L.C ^ 2 * sq (X-Y) := by
  let Z := grad c s X - grad c s Y
  have hz : Free Z := (grad_free _ _ _).sub (grad_free _ _ _)
  obtain ⟨W,hw,h⟩ := L.mean hs hx hy Z
  apply L.dual hs hw
  rw [← h,← inner_self,inner_sub,grad_apply X hz,grad_apply Y hz]

def step := 1 / (128 * L.C^2)
def ratio := Real.sqrt (1 - L.step / 128)

lemma step_pos : 0 < L.step := by have := L.C_pos; unfold step; positivity

lemma step_le : L.step ≤ 1 := by
  rw [step,div_le_iff₀ (by have := L.C_pos; positivity)]
  nlinarith [L.C_large]

lemma ratio_sq : L.ratio ^ 2 = 1 - L.step / 128 :=
  Real.sq_sqrt (by linarith [L.step_le])

lemma ratio_pos : 0 < L.ratio :=
  Real.sqrt_pos.mpr (by linarith [L.step_le])

lemma ratio_lt : L.ratio < 1 := by
  nlinarith [L.ratio_sq,L.step_pos]

lemma step_sq : L.step ^ 2 * L.C^2 = L.step/128 := by
  have := L.C_pos
  unfold step
  field_simp

end Bounds

end ChargeLimit.Chart
