import ChargeLimit.GLInserts

/-! Zero-radius limits of the two curl terms and the ordered curvature insertion. -/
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
open Complex (I)

def modes (u : Space) : Vec := fun m => ↑(u m)
def delta (i : Fin 4) : Vec := fun m => inc m i

lemma curl_zero (u : Space) (a m n : Fin 4) :
    curl 0 u a m n = I * wedge (modes u) a m n := by
  simp only [curl,wedge,diff_zero,modes]
  ring

lemma rotated_zero (l : ℝ) (i : Fin 4) (u w : Space) (a m n : Fin 4) :
    rotated l i 0 u w a m n = (l:ℂ) * I * wedge (delta i) a m n := by
  unfold rotated
  congr 1
  simp [leg_base,transport_base,Fin.sum_univ_four,delta,wedge]
  ring

lemma alternator_zero (v u : Space) (a b m n : Fin 4) :
    alternator 0 v u a b m n = 2 * wedge (delta a) b m n := by
  simp (config := {decide := true}) only [alternator,leg_base,Fin.sum_univ_four,order,
    ite_true,ite_false]
  simp [wedge,delta]
  ring

lemma star_modes (u : Space) (a m n : Fin 4) :
    star (wedge (modes u) a m n) = wedge (modes u) a m n := by
  rw [wedge_star]
  simp [modes]
  rfl

lemma star_delta (i a m n : Fin 4) :
    star (wedge (delta i) a m n) = wedge (delta i) a m n := by
  rw [wedge_star]
  simp [delta]
  rfl

end ChargeLimit.VectorLoop
