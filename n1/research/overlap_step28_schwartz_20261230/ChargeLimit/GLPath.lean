import ChargeLimit.GLWedge

/-! Positive stored links, inverse predecessors and transport up to the point of each left insertion. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}
variable {p q : Fin 4}

def leg (r : ℝ) (u : Space) (a m n : Fin 4) : Vec :=
  ![inc m a, z r u m * inc n a, -(z r u n * inc m a), -inc n a]

def transport (i : Fin 4) (r : ℝ) (w : Space) (m n : Fin 4) : Vec :=
  let x := inc m i
  let y := inc n i
  ![0, x, x + z r w m * y - z r w n * x,
    x + z r w m * y - z r w n * x - y]

def order (p q : Fin 4) : ℂ := if p < q then 1 else if q < p then -1 else 0

lemma leg_sum (r : ℝ) (u : Space) (a m n : Fin 4) :
    (∑ k, leg r u a m n k) = (r : ℂ) * wedge (diff r u) a m n := by
  rw [wedge,mul_sub,← mul_assoc,← mul_assoc (r:ℂ) _ (inc m a),diff_eq,diff_eq]
  simp [leg,Fin.sum_univ_succ]
  ring

lemma transport_end (i : Fin 4) (r : ℝ) (w : Space) (m n : Fin 4) :
    transport i r w m n 3 = (r:ℂ) * wedge (diff r w) i m n := by
  rw [wedge,mul_sub,← mul_assoc,← mul_assoc (r:ℂ) _ (inc m i),diff_eq,diff_eq]
  simp [transport]
  ring

lemma leg_base (u : Space) (a m n : Fin 4) :
    leg 0 u a m n = ![inc m a, inc n a, -inc m a, -inc n a] := by
  simp [leg,Infrared.z_zero]

lemma transport_base (i : Fin 4) (w : Space) (m n : Fin 4) :
    transport i 0 w m n = ![0,inc m i,inc n i,0] := by
  simp [transport,Infrared.z_zero]

end ChargeLimit.VectorLoop
