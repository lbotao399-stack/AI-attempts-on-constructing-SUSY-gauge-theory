import SlopeSelection.Facts
import SlopeSelection.Rescale
import SlopeSelection.Pair

/-! Smoothing is only used in an auxiliary logarithm. Its index is
invariant when the period step is exchanged for the cutoff step. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

open LatticeGap LatticeDag LatticeDag.Energy

def offset (X : Model) (i N : ℕ) : ℝ :=
  (1 + (X.K : ℝ)*i + (X.k : ℝ)*N)⁻¹

def blend (X : Model) (i N : ℕ) (a : ℝ) (z : ℂ) :=
  X.FP i N z + (a : ℂ) * X.F i N z

def depth (X : Model) (i N : ℕ) :=
  potential (X.V i) (blend X i N (offset X i N + 1)) (blend X i N (offset X i N))

def speed (X : Model) (i N : ℕ) :=
  slope (X.V i) (blend X i N (offset X i N + 1)) (blend X i N (offset X i N))

theorem offset_pos (X : Model) (i N : ℕ) : 0 < offset X i N := by
  unfold offset
  positivity

theorem offset_le (X : Model) (i N : ℕ) : offset X i N ≤ 1 := by
  apply inv_le_one_of_one_le₀
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem offset_move (X : Model) (i N : ℕ) :
    offset X (i+X.k) N = offset X i (N+X.K) := by unfold offset; push_cast; ring

variable {X : Model}

theorem offset_limit (h : Facts X) (i : ℕ) :
    Tendsto (offset X i) atTop (𝓝 0) := by
  have p : 0 < (X.k : ℝ) := by exact_mod_cast h.kpos
  apply tendsto_inv_atTop_zero.comp
  exact tendsto_atTop_add_const_left _ _
    (tendsto_natCast_atTop_atTop.const_mul_atTop p)

theorem blend_re (X : Model) (i N : ℕ) (a : ℝ) (z : ℂ) :
    (blend X i N a z).re = (X.FP i N z).re + a * (X.F i N z).re := by
  simp [blend]

theorem blend_pos (h : Facts X) (i N : ℕ) {a x : ℝ} (ha : 0 < a) (hx : x ∈ Icc X.lo X.hi) :
    0 < (blend X i N a x).re := by
  rw [blend_re]
  exact add_pos_of_nonneg_of_pos (h.real i N x hx).2.2.2.1
    (mul_pos ha (h.real i N x hx).2.1)

theorem norm_real_pos {z : ℂ} (im : z.im = 0) (p : 0 ≤ z.re) : ‖z‖ = z.re := by
  have e : z = (z.re : ℂ) := Complex.ext rfl (by simp [im])
  conv_lhs => rw [e, Complex.norm_real, Real.norm_of_nonneg p]

theorem norm_blend (h : Facts X) (i N : ℕ) {a x : ℝ} (ha : 0 < a) (hx : x ∈ Icc X.lo X.hi) :
    ‖blend X i N a x‖ = (X.FP i N x).re + a * (X.F i N x).re := by
  rw [norm_real_pos (by simp [blend, (h.real i N x hx).1, (h.real i N x hx).2.2.1]) (blend_pos h i N ha hx).le, blend_re]

theorem ratio_nn (h : Facts X) (i N : ℕ) {x : ℝ} (hx : x ∈ Icc X.lo X.hi) :
    0 ≤ X.rat i N x := by
  rw [h.ratio i N x hx]
  exact div_nonneg (h.real i N x hx).2.2.2.1 (h.real i N x hx).2.1.le

theorem norm_ratio (h : Facts X) (i N : ℕ) {a x : ℝ}
    (ha : 0 < a) (hx : x ∈ Icc X.lo X.hi) :
    ‖blend X i N a x‖ = (X.rat i N x + a) * (X.F i N x).re := by
  rw [norm_blend h i N ha hx, h.ratio i N x hx, add_mul,
    div_mul_cancel₀ _ (h.real i N x hx).2.1.ne']

theorem depth_formula (h : Facts X) (i N : ℕ) {x : ℝ} (hx : x ∈ Icc X.lo X.hi) :
    depth X i N x =
      (Real.log (X.rat i N x + (offset X i N + 1)) -
        Real.log (X.rat i N x + offset X i N)) / X.V i := by
  have p := offset_pos X i N
  have a := ratio_nn h i N hx
  have b := (h.real i N x hx).2.1
  rw [depth, potential, norm_ratio h i N (by positivity) hx, norm_ratio h i N p hx,
    Real.log_mul (by positivity) b.ne', Real.log_mul (by positivity) b.ne']
  ring

end SlopeSelection

#print axioms SlopeSelection.offset_pos
#print axioms SlopeSelection.offset_le
#print axioms SlopeSelection.offset_move
#print axioms SlopeSelection.offset_limit
#print axioms SlopeSelection.blend_re
#print axioms SlopeSelection.blend_pos
#print axioms SlopeSelection.norm_real_pos
#print axioms SlopeSelection.norm_blend
#print axioms SlopeSelection.ratio_nn
#print axioms SlopeSelection.norm_ratio
#print axioms SlopeSelection.depth_formula
