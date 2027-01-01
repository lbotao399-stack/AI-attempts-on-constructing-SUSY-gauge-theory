import ChargeLimit.CoordinateBall

/-! Uniform thresholds in total unnormalized squared chord distance, chosen before the period or cost. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Coordinates
open Tree (Vec Mat)
variable {g h : SU2} {u v : Vec}

open Force (chord)
open Forest (linkSq)
variable {V : GaugeField N} {U : GaugeField (N*2)}

namespace Control
variable {L : Bounds c} (T : Control L) (F : Form L)

def budget := L.C * (3 * T.coarse.C^2)
def factor := 128 * T.budget + 16
def radius := min (T.coarse.width^2) (T.fine.width^2 / (2*T.factor))
def constant := max (256 * T.D^2) 1024

lemma budget_pos : 0 < T.budget := by
  have := L.C_pos
  have := T.coarse.large
  unfold budget
  positivity

lemma factor_pos : 0 < T.factor := by unfold factor; linarith [T.budget_pos]

lemma radius_pos : 0 < T.radius := by
  have := T.coarse.pos
  have := T.fine.pos
  have := T.factor_pos
  unfold radius
  positivity

lemma constant_pos : 0 < T.constant := lt_of_lt_of_le (by norm_num) (le_max_right _ _)

lemma low (h : linkSq chord V < T.radius) : Inside V T.coarse.width :=
  inside (h.trans_le (min_le_left _ _)) T.coarse.pos

lemma slack (h : linkSq chord V < T.radius) :
    T.factor * linkSq chord V < T.fine.width^2 / 2 := by
  have hk := h.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (mul_pos (by norm_num) T.factor_pos)] at hk
  linarith

lemma input (h : linkSq chord V < T.radius) : ‖data V‖ ≤ L.margin :=
  norm_le T.coarse (T.low h)

def point (V : GaugeField N) := field (L.lift F.s (data V))

lemma projected (h : linkSq chord V < T.radius) : fermionLinks (point F V) = V :=
  ((L.fiber F.hs (T.input h)).product).trans (realize T.coarse (T.low h))

lemma fixed (h : linkSq chord V < T.radius) : Forest.Fixed (point F V) :=
  (L.fiber F.hs (T.input h)).fixed

lemma active (h : linkSq chord V < T.radius) : F.live (point F V) :=
  (F.chart _ (L.lift_le F.hs (T.input h))).1

end Control

end Coordinates

end ChargeLimit.Chart
