import MovingInverse

/-! A single action on measured rows. The column in the Riesz representation
is conjugate to the row. No index lowering by conjugation is assumed. -/

noncomputable section
open Finset XuGap.Sprint07 XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01
open scoped InnerProductSpace Matrix
namespace XuGap.MovingObserver
set_option maxHeartbeats 1600000

open XuGap.PositiveHistory XuGap.OriginalMeasure
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU2GWAlgebra
variable {n : ℕ} [NeZero n] (U : Config n)

omit [NeZero n] in
def row (x : Fine n) : Slot n → ℂ := star ⇑x

omit [NeZero n] in
def column (v : Slot n → ℂ) : Fine n := (WithLp.equiv 2 _).symm (star v)

omit [NeZero n] in
theorem row_column (v : Slot n → ℂ) : row (column v) = v := star_star _

omit [NeZero n] in
theorem column_row (x : Fine n) : column (row x) = x := by
  change (WithLp.equiv 2 _).symm (star (star ⇑x)) = x
  rw [star_star]; rfl

omit [NeZero n] in
theorem row_norm (x : Fine n) : rowSize (row x) = ‖x‖ := by
  have ht : rowSize (row x) = Real.sqrt (∑ i, ‖x i‖^2) := by
    unfold rowSize
    congr 1
    refine sum_congr rfl fun i _ => ?_
    change ‖star (x i)‖^2 = _
    rw [norm_star]
  rwa [← PiLp.norm_sq_eq_of_L2 _ x,Real.sqrt_sq (norm_nonneg _)] at ht

omit [NeZero n] in
theorem column_norm (v : Slot n → ℂ) : ‖column v‖ = rowSize v := by
  rw [← row_norm,row_column]

theorem row_action (h : ℝ) (x : Fine n) :
    row (action U h x) = row x ᵥ* smooth U h := by
  apply star_injective
  rw [Matrix.star_vecMul,row,row,star_star,star_star]
  change smooth U h *ᵥ ⇑x = star (smooth U h) *ᵥ ⇑x
  rw [smooth_star]

def reading (h : ℝ) (L : Fine n →ₗ[ℂ] Fine n) (v : Slot n → ℂ) :=
  row (column v - action U h (L (column v)))

theorem omitted (h : ℝ) (L : Fine n →ₗ[ℂ] Fine n) (v : Slot n → ℂ) :
    v - reading U h L v = row (L (column v)) ᵥ* smooth U h := by
  have hr (x y : Fine n) : row (x-y) = row x - row y := by
    change star (⇑x - ⇑y) = _
    rw [star_sub]
    rfl
  rw [reading,hr,row_column,row_action,sub_sub_cancel]

variable (β m : ℝ) (ha : gaugeDensity β U ≠ 0) (hm : 0 < m) (hm' : m < 1)
  {h : ℝ} (hh : 0 < h)
include ha hm hm' hh

theorem omitted_price (L : Fine n →ₗ[ℂ] Fine n)
    (hL : ∀ x, ‖L x‖ ≤ 4 * ‖x‖) (v : Slot n → ℂ) :
    rowSize ((v - reading U h L v) ᵥ* (massive U m)⁻¹) ≤ 2 * rowSize v / h ∧
    rowSize ((v - reading U h L v) ᵥ* centered U m) ≤ 2 * rowSize v / h := by
  rw [omitted]
  have hl : rowSize (row (L (column v))) ≤ 4 * rowSize v := by
    rw [row_norm, ← column_norm v]
    exact hL _
  constructor
  · rw [le_div_iff₀ hh]
    linarith only [(inverse_price U β m ha hm hm' hh _).trans hl]
  · rw [le_div_iff₀ hh]
    linarith only [(centered_price U β m ha hm hm' hh _).trans hl]

theorem changed_line (L : Fine n →ₗ[ℂ] Fine n)
    (hL : ∀ x, ‖L x‖ ≤ 4 * ‖x‖) (k : ℝ → Bool × Bool) (v u : Slot n → ℂ) :
    ∑ c ∈ heights U, ‖readBin U m c (k c) v u -
      readBin U m c (k c) (reading U h L v) (reading U h L u)‖ ≤
        12 * rowSize v * rowSize u / h := by
  have hv : rowSize (reading U h L v) ≤ 5 * rowSize v := by
    rw [reading,row_norm,← column_norm v]
    exact (norm_sub_le _ _).trans (by
      linarith only [smooth_contraction U h hh (L (column v)), hL (column v)])
  refine (read_change β m U ha hm hm'.le k v u _ _).trans ?_
  have hu := (omitted_price U β m ha hm hm' hh L hL u).1
  have hw := (omitted_price U β m ha hm hm' hh L hL v).1
  refine (add_le_add (mul_le_mul_of_nonneg_right hw (size_nonneg u))
    (mul_le_mul hu hv (size_nonneg _) ((size_nonneg _).trans hu))).trans_eq ?_
  ring

#print axioms XuGap.MovingObserver.row_column
#print axioms XuGap.MovingObserver.column_row
#print axioms XuGap.MovingObserver.row_norm
#print axioms XuGap.MovingObserver.column_norm
#print axioms XuGap.MovingObserver.row_action
#print axioms XuGap.MovingObserver.omitted
#print axioms XuGap.MovingObserver.omitted_price
#print axioms XuGap.MovingObserver.changed_line

end XuGap.MovingObserver
