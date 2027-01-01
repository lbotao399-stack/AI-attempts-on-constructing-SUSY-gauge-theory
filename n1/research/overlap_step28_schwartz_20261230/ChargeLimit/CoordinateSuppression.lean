import ChargeLimit.CoordinatePeak

/-! An undivided Gaussian suppression estimate for every fine field in the fiber, including fields killed by the cutoff. -/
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

variable {K : Force.Collar c} (hb : Optimum.Large K β) (hs : |4/β| ≤ L.radius)

lemma exp_compare {a b d C : ℝ} (hb : 0 < β) (hc : 0 < C) (ha : 0 < a) (hp : 0 < b)
    (h : d ≤ C * (4/β * (Real.log b - Real.log a))) :
    a ≤ b * Real.exp (-(β/(4*C)) * d) := by
  apply (Real.log_le_log_iff ha (mul_pos hp (Real.exp_pos _))).mp
  rw [Real.log_mul hp.ne' (Real.exp_pos _).ne',Real.log_exp]
  field_simp at h ⊢
  linarith

theorem gaussian (h : linkSq chord V < T.radius) (hp : fermionLinks U = V) :
    wilsonWeight β c U ≤ wilsonWeight β c (point (weighted L hb hs) V) *
      Real.exp (-(β/(4*T.constant)) *
        distance (Forest.reduce U) (point (weighted L hb hs) V)) := by
  have h0 := T.hot hb hs h
  rcases le_or_gt (wilsonWeight β c U) 0 with he|he
  · exact he.trans (mul_pos h0 (Real.exp_pos _)).le
  apply exp_compare hb.positive T.constant_pos he h0
  have hd := T.gap (weighted L hb hs) h hp he
  refine hd.trans (le_of_eq (congrArg (T.constant * ·) ?_))
  change Tree.rate β c U - Tree.rate β c (point (weighted L hb hs) V) = _
  rw [Tree.rate,Tree.rate]
  ring

include hb hs in
theorem profile (h : linkSq chord V < T.radius) :
    Optimum.profile β L.valid V =
      L.reduced (4/β) (data V) - action c (4/β) (0:Field N) := by
  rw [Optimum.profile,← (T.maximizes hb hs h).value L.valid]
  exact ((weighted L hb hs).chart _ (L.lift_le hs (T.input h))).2

theorem classical_gap (h : linkSq chord V < T.radius) (hp : fermionLinks U = V) :
    distance (Forest.reduce U) (point (classical L) V) ≤
      T.constant * (Tree.wilson U - Optimum.minimum V) := by
  rw [← (T.minimizes h).value]
  exact T.gap (classical L) h hp trivial

end Control

end Coordinates

end ChargeLimit.Chart
