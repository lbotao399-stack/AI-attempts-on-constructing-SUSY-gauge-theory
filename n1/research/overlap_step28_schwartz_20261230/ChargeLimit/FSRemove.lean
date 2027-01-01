import ChargeLimit.FSLowPart
import ChargeLimit.FSSample

/-! An exact logarithmic subtraction on a common ball, with all cells outside that ball retained. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FiniteScreen

open Annulus (axis index cell boxes lead)
open Screening (mesh mesh_pos)
open Propagator (label momentum)
open VectorLoop (unitDir)
open Infrared (curve rad ratio omega)
variable {i j : Fin 4} {r s t h C D : ℝ} {x y u v : Space}
variable {N : ℕ+} {k : Lattice N}

def core (N : ℕ+) (i j : Fin 4) :=
  (Annulus.region ((N.val:ℝ)/4)).indicator (lead i j)

def pack (N : ℕ+) (i j : Fin 4) (x : Space) :=
  (boxes N).indicator (fun y => shift i j N (center y) + tail i j y) x -
    core N i j x

lemma core_int (N : ℕ+) (i j : Fin 4) : Integrable (core N i j) :=
  (Annulus.lead_int _ i j).integrable_indicator (Annulus.meas _)

lemma pack_int (N : ℕ+) (i j : Fin 4) : Integrable (pack N i j) :=
  (((centers_int (shift i j N) N).add (tail_int N i j)).integrable_indicator
    (Annulus.boxes_meas N)).sub (core_int N i j)

lemma core_zero (n : 4 ≤ N.val) (i j : Fin 4) (hx : x ∉ boxes N) :
    core N i j x = 0 := by
  apply Set.indicator_of_notMem
  exact fun h => hx (Annulus.covered n h.2)

lemma core_integral (e : i ≠ j) (n : 4 ≤ N.val) :
    (∫ x, core N i j x) =
      -Annulus.charge * Real.log (N.val:ℝ) + Annulus.charge * Real.log 4 := by
  have hn : (4:ℝ) ≤ N.val := by exact_mod_cast n
  have ht : 1 ≤ (N.val:ℝ)/4 := by linarith
  rw [core,integral_indicator (Annulus.meas _),Annulus.angular ht e,
    Real.log_div (period_pos N).ne' (by norm_num),Annulus.charge]
  ring

lemma pack_eq (N : ℕ+) (i j : Fin 4) :
    (∫ x, pack N i j x) =
      (∑ k : Lattice N, correction i j (rad k) (index k)) +
      (∫ x in boxes N, tail i j x) - (∫ x, core N i j x) := by
  have hi : IntegrableOn (fun y => shift i j N (center y) + tail i j y) (boxes N) :=
    (centers_int _ _).add (tail_int N i j)
  unfold pack
  rw [integral_sub (hi.integrable_indicator (Annulus.boxes_meas N)) (core_int _ _ _),
    integral_indicator (Annulus.boxes_meas N),integral_add (centers_int _ _) (tail_int N i j),centers_sum]
  rfl

end ChargeLimit.FiniteScreen
