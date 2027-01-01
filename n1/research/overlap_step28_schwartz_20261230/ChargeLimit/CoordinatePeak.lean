import ChargeLimit.CoordinateGlobal

/-! The stationary representatives are global extrema, and every global extremizer reduces to the same representative. -/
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

open Optimum (Minimizes Maximizes)

theorem minimizes (h : linkSq chord V < T.radius) : Minimizes V (point (classical L) V) :=
  ⟨T.projected _ h,fun _ hp => T.best (classical L) h hp trivial⟩

theorem minimizes_iff (h : linkSq chord V < T.radius) (hp : fermionLinks U = V) :
    Minimizes V U ↔ Forest.reduce U = point (classical L) V := by
  have hm := T.minimizes h
  constructor
  · intro he
    exact T.rigidity (classical L) h hp trivial (he.2 _ hm.1)
  intro he
  refine ⟨hp,fun W hw => ?_⟩
  rw [← Forest.reduce_wilson U,he]
  exact hm.2 W hw

variable {K : Force.Collar c} (hb : Optimum.Large K β) (hs : |4/β| ≤ L.radius)

lemma hot (h : linkSq chord V < T.radius) :
    0 < wilsonWeight β c (point (weighted L hb hs) V) := T.active (weighted L hb hs) h

theorem maximizes (h : linkSq chord V < T.radius) :
    Maximizes β c V (point (weighted L hb hs) V) := by
  let R := point (weighted L hb hs) V
  have hp : 0 < wilsonWeight β c R := T.hot hb hs h
  refine ⟨T.projected _ h,fun W hw => ?_⟩
  rcases le_or_gt (wilsonWeight β c W) 0 with he|he
  · exact he.trans hp.le
  have hr : Tree.rate β c R ≤ Tree.rate β c W := T.best (weighted L hb hs) h hw he
  rw [Tree.rate,Tree.rate] at hr
  have hl := le_of_mul_le_mul_left hr (div_pos (by norm_num) hb.positive)
  exact (Real.log_le_log_iff he hp).mp (by linarith)

theorem maximizes_iff (h : linkSq chord V < T.radius) (hp : fermionLinks U = V) :
    Maximizes β c V U ↔ Forest.reduce U = point (weighted L hb hs) V := by
  have hm := T.maximizes hb hs h
  constructor
  · intro he
    have h1 := he.2 _ hm.1
    have h0 := T.hot hb hs h
    exact T.rigidity (weighted L hb hs) h hp (h0.trans_le h1)
      (Optimum.rate_mono hb.positive h0 h1)
  intro he
  refine ⟨hp,fun W hw => ?_⟩
  rw [← Optimum.reduced_weight L.valid β U,he]
  exact hm.2 W hw

theorem profile_zero (h : linkSq chord V < T.radius) :
    Optimum.minimum V = L.reduced 0 (data V) := by
  rw [← (T.minimizes h).value,Bounds.reduced]
  exact (Chart.classical c _).symm

end Control

end Coordinates

end ChargeLimit.Chart
