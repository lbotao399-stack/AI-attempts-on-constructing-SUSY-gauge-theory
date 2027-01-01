import ChargeLimit.CubicOptimizer

/-! One period-independent estimate for the extremal value, the full section, its derivative and the reduced Hessian. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Bounds
variable (L : Bounds c) {X Y Z : Field N}

def amplitude (s : ℝ) (A : Tree.Links N) := |s| + ‖A‖

theorem cubic : ∃ ε C D : ℝ, 0 < ε ∧ 0 < C ∧ 0 < D ∧
    ∀ {N : ℕ+} (s : ℝ) (A : Tree.Links N), amplitude s A < ε →
    |L.reduced s A - action c s (0:Field N) - Tree.effective A / 4| ≤
      C * amplitude s A * Forest.mass A ∧
    sq (L.lift s A - encode (Forest.optimum N A)) ≤
      (D * amplitude s A)^2 * sq (encode (Forest.optimum N A)) ∧
    ∀ B : Tree.Links N,
    sq (fderiv ℝ (L.lift s) A B - encode (Forest.optimum N B)) ≤
      (D * amplitude s A)^2 * sq (encode (Forest.optimum N B)) ∧
    |diag (L.reduced s) A B - Tree.effective B / 2| ≤
      C * amplitude s A * Forest.mass B := by
  obtain ⟨P⟩ := L.modulus
  have hk : 0 < 1+L.K := add_pos one_pos L.K_pos
  refine ⟨min L.margin (P.width/(1+L.K)),P.error*(1+L.K),768*P.K*(1+L.K),
    lt_min L.margin_pos (div_pos P.width_pos hk),mul_pos P.error_pos hk,
    mul_pos (mul_pos (by norm_num) P.large) hk,?_⟩
  intro N s A h
  obtain ⟨ha,hr⟩ := lt_min_iff.mp h
  have hv : ‖A‖ ≤ amplitude s A := le_add_of_nonneg_left (abs_nonneg _)
  have hu : (1+L.K)*amplitude s A ≤ P.width :=
    (lt_div_iff₀' hk).mp hr |>.le
  have hs : |s| ≤ (1+L.K)*amplitude s A :=
    (le_add_of_nonneg_right (norm_nonneg A)).trans
      (le_mul_of_one_le_left ((norm_nonneg _).trans hv) (le_add_of_nonneg_right L.K_pos.le))
  have hh := mul_le_mul_of_nonneg_left hv hk.le
  have hw := hv.trans_lt ha
  rw [mul_assoc P.error, mul_assoc (768*P.K)]
  refine ⟨P.pinch hu hs hw.le hh,P.displacement hu hs hw.le hh,fun B => ?_⟩
  exact ⟨P.differential hu hs hw hh B,P.hessian_bound hu hs hw hh B⟩

end Bounds

end ChargeLimit.Chart
