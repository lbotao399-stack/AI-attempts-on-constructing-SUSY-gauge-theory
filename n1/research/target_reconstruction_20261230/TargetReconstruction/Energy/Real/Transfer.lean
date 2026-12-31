import TargetReconstruction.Energy.Real.Uniform
import TargetReconstruction.Energy.Real.Shift
import TargetReconstruction.Energy.Slope.Functions

/-! Port to Lean 4.32 of `n1/research/overlap_real_slopes_20261231/RealSlopes/Transfer.lean` (#2558, Guo Shaoyang).

 Apply the unchanged clipped integral theorem and the original shift chain to the normalized partitions. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped BigOperators ENNReal Interval ComplexConjugate
open LatticeDag LatticeDag.Energy SlopeSelection

namespace RealSlopes

variable {X : Model}

/-- The price of a window; it depends on the interval and on the constants only. -/
def priceOf (X : Model) (m b k : ℝ) : ℝ := 2 * allowance X.lo X.hi (X.R/2) (|m| + 2 + |b|) k

def heightOf (X : Model) (m b : ℝ) : ℝ := 2 * heightCap (rise X.R) (X.R/2) (|m| + 2 + |b|)

theorem priceOf_nonneg (h : RealData X) (m b : ℝ) {k : ℝ} (hk : 0 < k) : 0 ≤ priceOf X m b k := by
  have ht := h.R
  have e : 0 ≤ |m| + 2 + |b| := by positivity
  have a := constant_nonneg (show 0 < X.R/2 by linarith) e
  have b := ray_nonneg hk (sub_nonneg.mpr (real_ordered h).le)
  have c := density_nonneg e
  have d := sub_nonneg.mpr (real_ordered h).le
  unfold priceOf allowance polePrice
  positivity

theorem real_depth_control (h : RealData X) {m b : ℝ} (B : Bounds X m b) {k : ℝ} (hk : 0 < k) (i N : ℕ) :
    ∃ G, Control X.lo X.hi (rise X.R) (heightOf X m b) k (priceOf X m b k) (depth X i N) (speed X i N) G := by
  have p := offset_pos X i N
  have q := offset_le X i N
  obtain ⟨u⟩ := real_supplies h B i N _ (add_pos p one_pos) (by linarith)
  obtain ⟨v⟩ := real_supplies h B i N _ p (by linarith)
  have pos (a) (ha : (0 : ℝ) < a) (x) (hx : x ∈ Icc X.lo X.hi) :
      0 < (normalize (|m| + 2) (X.V i) (blend X i N a) x).re := by
    rw [re_normalize]
    exact mul_pos (Real.exp_pos _) (real_blend_pos h _ _ ha hx)
  obtain ⟨G,hG⟩ := uniform_pair u v (pos _ (add_pos p one_pos)) (pos _ p) (by
    intro x hx
    rw [norm_normalize, norm_normalize, real_norm_blend h _ _ p hx, real_norm_blend h _ _ (add_pos p one_pos) hx]
    exact mul_le_mul_of_nonneg_left (by linarith [(h.real i N x hx).2.1]) (Real.exp_pos _).le) hk
  exact ⟨G, unscale (fun _ hx => real_blend_pos h i N (add_pos p one_pos) hx)
    (fun _ hx => real_blend_pos h i N p hx) G hG⟩

/-- Two readings of one lattice at one bare coupling, which may belong to two schedules: the depths differ by the ratio of the volumes. -/
theorem real_depth_step {X' : Model} (h : RealData X) (h' : RealData X') {i j N N' : ℕ} {x y : ℝ} (hx : x ∈ Icc X.lo X.hi)
    (hy : y ∈ Icc X'.lo X'.hi) (same : X.q i N = X'.q j N') (off : offset X i N = offset X' j N')
    (eq : (X.b i N x).re = (X'.b j N' y).re) :
    depth X i N x * X.V i = depth X' j N' y * X'.V j := by
  have r : X.rat i N x = X'.rat j N' y := by
    rw [Model.rat, Model.rat, eq, same]
  rw [real_depth_formula h _ _ hx, real_depth_formula h' _ _ hy, r, off,
    div_mul_cancel₀ _ (real_vpos h _).ne', div_mul_cancel₀ _ (real_vpos h' _).ne']

theorem real_speed_cont (h : RealData X) (i N : ℕ) :
    ContinuousOn (speed X i N) (Icc X.lo X.hi) := by
  obtain ⟨m, hm⟩ := h.size
  obtain ⟨b, hb⟩ := h.magnetic
  obtain ⟨_, b⟩ := real_depth_control h ⟨hm, hb⟩ zero_lt_one i N
  exact b.cont

end RealSlopes
