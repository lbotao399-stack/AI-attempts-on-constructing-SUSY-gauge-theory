import ChargeLimit.FlatGauge.Plane

/-! Parallel transport backwards along one periodic line. A transverse link at depth r+1 differs from a shifted one at depth r by a conjugated square. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FlatGauge

open Force (chord action)
open Bulk (count)
variable {N : ℕ+} {V : GaugeField N} {U : GaugeField (N*2)}
  {x : Paper.Lattice N} {i j : Fin 4} {L : ℕ+} {r : ℕ} {a b d δ ε : ℝ}

def back (V : GaugeField N) (i : Fin 4) : ℕ → Paper.Lattice N → SU2
  | 0, _ => 1
  | r+1, x => back V i r (x-unitStep i) * V (x-unitStep i,i)

def along (V : GaugeField N) (i : Fin 4) (r : ℕ) := gaugeTransform (back V i r) V

lemma back_next (V : GaugeField N) (i : Fin 4) (r : ℕ) (x : Paper.Lattice N) :
    back V i (r+1) (x + unitStep i) = back V i r x * V (x,i) := by
  rw [back,add_sub_cancel_right]

lemma cycle (V : GaugeField N) (i j : Fin 4) (r : ℕ) (x : Paper.Lattice N) :
    along V i (r+1) (x+unitStep i,j) =
      (back V i r x * plaquette V x i j * (back V i r x)⁻¹) * along V i r (x,j) := by
  simp only [along,gaugeTransform,back_next,add_right_comm x (unitStep i) (unitStep j),plaquette]
  group

lemma triangle (V : GaugeField N) (i j : Fin 4) (r : ℕ) (x : Paper.Lattice N) :
    chord (along V i (r+1) (x+unitStep i,j)) ≤
      chord (along V i r (x,j)) + chord (plaquette V x i j) := by
  rw [cycle,add_comm]
  exact (Forest.su.mul _ _).trans_eq (by rw [Forest.su.conj])

lemma origin (V : GaugeField N) (i : Fin 4) : along V i 0 = V := by
  funext e
  simp [along,gaugeTransform,back]

end ChargeLimit.FlatGauge
