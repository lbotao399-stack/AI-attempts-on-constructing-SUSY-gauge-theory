import ChargeLimit.CoordinateCut

/-! A comparison to the unrelaxed crossing field forces any near-optimal representative into a small total energy ball. -/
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

lemma chart_gap (h : linkSq chord V < T.radius) {X : Field N}
    (hx : ‖X‖ ≤ L.radius) (hf : Fiber (data V) X) :
    F.cost (point F V) + sq (X - L.lift F.s (data V))/256 ≤ F.cost (field X) := by
  have ha := T.input h
  have he := L.least F.hs ha hx hf
  rw [point,(F.chart _ (L.lift_le F.hs ha)).2,(F.chart _ hx).2]
  linarith

lemma trial (h : linkSq chord V < T.radius) : F.cost (point F V) ≤ T.budget * linkSq chord V := by
  have ha := T.input h
  have hx : ‖seed N (data V)‖ ≤ L.radius :=
    (seed_le _).trans (ha.trans (by linarith [L.margin_le,L.pos]))
  have he := T.chart_gap F h hx (seed_fiber (data V))
  have hu := L.growth F.hs hx
  rw [seed_mass] at hu
  rw [(F.chart _ hx).2] at he
  have hm := mul_le_mul_of_nonneg_left (mass_le T.coarse (T.low h)) L.C_pos.le
  rw [budget,mul_assoc]
  linarith [nonneg (seed N (data V) - L.lift F.s (data V))]

lemma total (h : linkSq chord V < T.radius) (hp : fermionLinks U = V) (hu : F.live U) :
    linkSq chord (Forest.reduce U) ≤
      128 * (F.cost U - F.cost (point F V)) + T.factor * linkSq chord V := by
  have hd := Forest.bounded U
  rw [hp] at hd
  rw [factor]
  linarith [F.reserve U hu,T.trial F h]

lemma centered (h : linkSq chord V < T.radius) :
    linkSq chord (point F V) ≤ T.factor * linkSq chord V := by
  have he := Forest.control (T.fixed F h)
  rw [T.projected F h] at he
  rw [factor]
  linarith [F.reserve _ (T.active F h),T.trial F h]

end Control

end Coordinates

end ChargeLimit.Chart
