import ChargeLimit.Periodic.Turn

/-! The real Wilson action differs from its quadratic value by at most a t²λ/32 fraction, uniformly in N. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
open Screening (mesh mesh_pos)
open RealWave (energy waves)
open Probe (faceCap)
variable {N : ℕ+} {h m n K L r t : ℝ} {i j : Fin 4} {c : Root} {s : Bool}
open HardStep (mode)
open Screening (circulation probe planes Plaq latticeSq wilsonCost)
variable {p : Plaq N} {x : Lattice N}

lemma single_cost (N : ℕ+) (i j : Fin 4) (s : Bool) (ht : |t| ≤ 1) :
    |Screening.bare (Secant.path N i j s t) - t^2 * (Tree.kinetic (mode i j s N) / 16)| ≤
      fraction N t * (t^2 * (Tree.kinetic (mode i j s N) / 16)) := by
  have he : Tree.kinetic (mode i j s N) / 16 =
      ∑ p ∈ planes N, Tree.lengthSq (circulation (mode i j s N) p) / 8 := by
    rw [← Screening.total,← Finset.sum_div]
    ring
  rw [he,Screening.bare,Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [path_face,angle,length_sq]
  exact turn_bound ht (circulation_sq i j s p)

theorem wilson_cost (N : ℕ+) (e : i ≠ j) (ht : |t| ≤ 1) :
    |Secant.cost N i j t - t^2 * Screening.wilsonCost N| ≤ fraction N t * (t^2 * Screening.wilsonCost N) := by
  have he : Screening.wilsonCost N =
      Tree.kinetic (mode i j false N) / 16 + Tree.kinetic (mode i j true N) / 16 :=
    (Screening.cost (opposite N) e).symm
  rw [he,Secant.cost,mul_add,mul_add,add_sub_add_comm]
  exact (abs_add_le _ _).trans
    (add_le_add (single_cost N i j false ht) (single_cost N i j true ht))

lemma fraction_le (N : ℕ+) (t : ℝ) : fraction N t ≤ t^2 / 8 :=
  (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (lattice_small N) (sq_nonneg t))
    (by norm_num : (0:ℝ) ≤ 32)).trans_eq (by ring)

end ChargeLimit.VectorLoop.WindowBound
