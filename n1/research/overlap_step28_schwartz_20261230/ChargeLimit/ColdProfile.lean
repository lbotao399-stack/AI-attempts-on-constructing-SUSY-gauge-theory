import ChargeLimit.ColdCenter

/-! Moving the extremizer does not increase the cutoff error beyond the larger of two affine comparisons. -/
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
variable {L : Bounds c} {T : Control L}

namespace Zone
variable (Z : Zone T) (F : Form L)

variable {K : Force.Collar c}

theorem profile_change (hb : Optimum.Large K β) (hs : |4/β| ≤ L.radius)
    (h : linkSq chord V < Z.radius) :
    |Optimum.profile β L.valid V - Optimum.minimum V| ≤
      charge (T:=T) * linkSq chord V / β := by
  have hv := Z.low h
  have ha := T.input hv
  have hu := (abs_le.mp (Z.cost_error (classical L) hb.positive h)).1
  have hl := (abs_le.mp (Z.cost_error (weighted L hb hs) hb.positive h)).2
  have hp := (T.minimizes hv).2 _ (T.projected (weighted L hb hs) hv)
  have hm : Tree.wilson (point (classical L) V) = Optimum.minimum V := (T.minimizes hv).value
  rw [hm] at hp hu
  rw [T.profile hb hs hv,Bounds.reduced,abs_le]
  change Tree.wilson (point (weighted L hb hs) V) -
    (action c (4/β) (L.lift (4/β) (data V)) - action c (4/β) (0:Field N)) ≤ _ at hl
  have he := L.least hs ha (L.lift_le (classical L).hs ha) (L.fiber (classical L).hs ha)
  constructor
  · linarith only [hp,hl]
  · linarith only [hu,he,nonneg (L.lift (classical L).s (data V) - L.lift (4/β) (data V))]

end Zone

end Control

end Coordinates

end ChargeLimit.Chart
