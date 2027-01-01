import ChargeLimit.CoordinateEnergy

/-! A global quadratic gap on the complete compact fiber after anchoring, with no chart hypothesis on the competitor. -/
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

lemma interior (h : linkSq chord V < T.radius) (hp : fermionLinks U = V)
    (hu : linkSq chord (Forest.reduce U) < T.fine.width^2) :
    distance (Forest.reduce U) (point F V) ≤ T.constant * (F.cost U - F.cost (point F V)) := by
  have hi := inside hu T.fine.pos
  have hx := field_norm T.fine hi
  have he := T.chart_gap F h hx (reduced_fiber hp)
  have hd := T.distance_le hx (L.lift_le F.hs (T.input h))
  rw [field_eq T.fine hi,F.invariant] at he
  rw [field_eq T.fine hi] at hd
  let Z := encode (data (Forest.reduce U)) - L.lift F.s (data V)
  have ha : sq Z ≤ 256 * (F.cost U - F.cost (point F V)) := by unfold Z; linarith
  have hz : 0 ≤ F.cost U - F.cost (point F V) := by linarith [nonneg Z]
  refine hd.trans ((mul_le_mul_of_nonneg_left ha (sq_nonneg _)).trans ?_)
  rw [← mul_assoc,mul_comm (T.D^2)]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) hz

lemma exterior (h : linkSq chord V < T.radius) (hp : fermionLinks U = V)
    (hu : F.live U) (ho : T.fine.width^2 ≤ linkSq chord (Forest.reduce U)) :
    distance (Forest.reduce U) (point F V) ≤ T.constant * (F.cost U - F.cost (point F V)) := by
  have he := T.total F h hp hu
  have hs := T.slack h
  have ha := T.centered F h
  have hz : 0 ≤ F.cost U - F.cost (point F V) := by linarith [sq_nonneg T.fine.width]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right (256 * T.D^2) 1024) hz)
  linarith [triangle (Forest.reduce U) (point F V)]

theorem gap (h : linkSq chord V < T.radius) (hp : fermionLinks U = V) (hu : F.live U) :
    distance (Forest.reduce U) (point F V) ≤ T.constant * (F.cost U - F.cost (point F V)) := by
  rcases lt_or_ge (linkSq chord (Forest.reduce U)) (T.fine.width^2) with hi|ho
  · exact T.interior F h hp hi
  exact T.exterior F h hp hu ho

theorem best (h : linkSq chord V < T.radius) (hp : fermionLinks U = V) (hu : F.live U) :
    F.cost (point F V) ≤ F.cost U :=
  sub_nonneg.mp (nonneg_of_mul_nonneg_right
    ((distance_nonneg _ _).trans (T.gap F h hp hu)) T.constant_pos)

theorem rigidity (h : linkSq chord V < T.radius) (hp : fermionLinks U = V) (hu : F.live U)
    (he : F.cost U ≤ F.cost (point F V)) : Forest.reduce U = point F V :=
  distance_zero ((T.gap F h hp hu).trans
    (mul_nonpos_of_nonneg_of_nonpos T.constant_pos.le (sub_nonpos.mpr he)))

end Control

end Coordinates

end ChargeLimit.Chart
