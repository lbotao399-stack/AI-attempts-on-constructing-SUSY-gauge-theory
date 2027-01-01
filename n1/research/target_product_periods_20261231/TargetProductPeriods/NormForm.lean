import TargetProductPeriods.TwoScales

/-! Scale a bounded tuple using a single positive factor, without changing the order of its entries. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {k : ℕ} {D : Box k} {A : ArrayForm (Sites k)} {s : Fin k → Orders}

theorem samples_scale {m : ℕ} (u : Factors k) (z : ℂ) :
    rowSamples A m (z • u) = fun n => z^k * rowSamples A m u n := by
  funext n
  simp only [rowSamples,tensor_rescale,map_smul,smul_eq_mul]

theorem unit_scale (h : Separated D) {u : Factors k} (hu : InBox u D) {a : ℝ}
    (_ha : 0 < a) : InBox ((a : ℂ)⁻¹ • u) D := by
  exact fun i => supported_scale (h.compact i).isClosed (hu i) _

theorem norm_down {m n : ℕ} {u : Factors k} {a C : ℝ}
    (ha : 0 < a) (hb : ‖A m n (Boundary.tensor ((a : ℂ)⁻¹ • u))‖ ≤ C) :
    ‖A m n (Boundary.tensor u)‖ ≤ a^k * C := by
  rw [tensor_rescale,map_smul,norm_smul,norm_pow,norm_inv,Complex.norm_of_nonneg ha.le,
    inv_pow] at hb
  exact (inv_mul_le_iff₀ (pow_pos ha k)).mp hb

end
end TargetReconstruction.UniformOrder
