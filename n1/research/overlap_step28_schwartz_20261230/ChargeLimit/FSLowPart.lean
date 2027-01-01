import ChargeLimit.FSLowLimit

/-! Absolute convergence of the infinite half-integer correction defining the finite part. -/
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

theorem soft_int (e : i ≠ j) : Integrable (soft i j 0) := by
  obtain ⟨C,hC,h⟩ := low_bound e
  have hm : AEStronglyMeasurable (soft i j 0) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun N => (low_int N i j).aestronglyMeasurable) (Eventually.of_forall (low_limit i j))
  refine (VectorLoop.major_int.const_mul C).mono' hm ?_
  filter_upwards [VectorLoop.ae_pos] with x hx
  rw [Real.norm_eq_abs]
  refine le_of_tendsto (low_limit i j x).abs ?_
  filter_upwards [eventually_four] with N n
  exact (h n x).trans (mul_le_mul_of_nonneg_left (power_major hx) hC)

lemma low_eq (i j : Fin 4) (N : ℕ+) :
    (∫ x, low N i j x) =
      (∑ k : Lattice N, discrete i j (rad k) (index k)) - ∫ x in boxes N, tail i j x := by
  rw [low,integral_indicator (Annulus.boxes_meas N)]
  unfold soft
  rw [integral_sub (centers_int _ _) (tail_int N i j),centers_sum]
  rfl

end ChargeLimit.FiniteScreen
