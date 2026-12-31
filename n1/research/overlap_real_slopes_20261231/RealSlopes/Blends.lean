import RealSlopes.Data
import SlopeSelection.Blend

/-! The positive blends of #2368 only use realness and the geometry of the disk. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped BigOperators ENNReal Interval ComplexConjugate
open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection

namespace RealSlopes

variable {X : Model}

theorem real_offset_limit (h : RealData X) (i : ℕ) :
    Tendsto (offset X i) atTop (𝓝 0) := by
  have p : 0 < (X.k : ℝ) := by exact_mod_cast h.kpos
  apply tendsto_inv_atTop_zero.comp
  exact tendsto_atTop_add_const_left _ _
    (tendsto_natCast_atTop_atTop.const_mul_atTop p)

theorem real_blend_pos (h : RealData X) (i N : ℕ) {a x : ℝ} (ha : 0 < a) (hx : x ∈ Icc X.lo X.hi) :
    0 < (blend X i N a x).re := by
  rw [blend_re]
  exact add_pos_of_nonneg_of_pos (h.real i N x hx).2.2.2.1
    (mul_pos ha (h.real i N x hx).2.1)

theorem real_norm_blend (h : RealData X) (i N : ℕ) {a x : ℝ} (ha : 0 < a) (hx : x ∈ Icc X.lo X.hi) :
    ‖blend X i N a x‖ = (X.FP i N x).re + a * (X.F i N x).re := by
  rw [norm_real_pos (by simp [blend, (h.real i N x hx).1, (h.real i N x hx).2.2.1]) (real_blend_pos h i N ha hx).le, blend_re]

theorem real_ratio_nn (h : RealData X) (i N : ℕ) {x : ℝ} (hx : x ∈ Icc X.lo X.hi) :
    0 ≤ X.rat i N x := by
  rw [h.ratio i N x hx]
  exact div_nonneg (h.real i N x hx).2.2.2.1 (h.real i N x hx).2.1.le

theorem real_norm_ratio (h : RealData X) (i N : ℕ) {a x : ℝ}
    (ha : 0 < a) (hx : x ∈ Icc X.lo X.hi) :
    ‖blend X i N a x‖ = (X.rat i N x + a) * (X.F i N x).re := by
  rw [real_norm_blend h i N ha hx, h.ratio i N x hx, add_mul,
    div_mul_cancel₀ _ (h.real i N x hx).2.1.ne']

theorem real_depth_formula (h : RealData X) (i N : ℕ) {x : ℝ} (hx : x ∈ Icc X.lo X.hi) :
    depth X i N x =
      (Real.log (X.rat i N x + (offset X i N + 1)) -
        Real.log (X.rat i N x + offset X i N)) / X.V i := by
  have p := offset_pos X i N
  have a := real_ratio_nn h i N hx
  have b := (h.real i N x hx).2.1
  rw [depth, potential, real_norm_ratio h i N (by positivity) hx, real_norm_ratio h i N p hx,
    Real.log_mul (by positivity) b.ne', Real.log_mul (by positivity) b.ne']
  ring

end RealSlopes

#print axioms RealSlopes.real_offset_limit
#print axioms RealSlopes.real_blend_pos
#print axioms RealSlopes.real_norm_blend
#print axioms RealSlopes.real_ratio_nn
#print axioms RealSlopes.real_norm_ratio
#print axioms RealSlopes.real_depth_formula
