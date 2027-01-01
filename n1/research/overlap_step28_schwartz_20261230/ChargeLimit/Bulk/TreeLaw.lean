import ChargeLimit.Bulk.OneLink

/-! The tree transports of a fixed field under independent site rotations have product Haar law for Gaussian tests. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Haar (Links law Edge)
open Force (chord faces)
variable {N : ℕ+} {x y : Lattice N} {i j k : Fin 4} {β r s : ℝ} {c : SU2 → ℝ}

def turn (V : GaugeField N) (x : Lattice N) (g : Links (Lattice N)) :=
  gaugeTransform g V (x,dir x)

lemma turn_cont (V : GaugeField N) (x : Lattice N) : Continuous (turn V x) :=
  ((continuous_apply x).mul continuous_const).mul
    (continuous_apply (x + unitStep (dir x))).inv

lemma turn_pivot (V : GaugeField N) (hx : x ≠ corner N)
    (g : Links (Lattice N)) (z : SU2) :
    turn V x (changeAt x z g) = z * turn V x g := by
  have h := ne_of_apply_ne height (height_up hx).ne'
  simp only [turn,gaugeTransform,hit,miss h,mul_assoc]

lemma turn_fixed (V : GaugeField N) (hy : y ≠ corner N) (h : x ≠ y)
    (ho : height x ≤ height y) (g : Links (Lattice N)) (z : SU2) :
    turn V y (changeAt x z g) = turn V y g := by
  have he := ne_of_apply_ne height (ho.trans_lt (height_up hy)).ne'
  simp only [turn,gaugeTransform,miss h.symm,miss he]

theorem tree_law (V : GaugeField N) (s : ℝ) :
    (∫ g, ∏ x ∈ vertices N, Gibbs.kernel s (turn V x g) ∂rotations N) =
      Gibbs.gaussian s ^ (vertices N).card := by
  refine peel (F:=fun x g => Gibbs.kernel s (turn V x g)) id height
    (fun x _ => (kernel_cont s).comp (turn_cont V x)) ?_ ?_
  · intro x hx g
    simp only [id_eq,turn_pivot V (vertex.mp hx),moved]
  intro x _ y hy he ho g z
  rw [id_eq,turn_fixed V (vertex.mp hy) he ho]

end ChargeLimit.Bulk
