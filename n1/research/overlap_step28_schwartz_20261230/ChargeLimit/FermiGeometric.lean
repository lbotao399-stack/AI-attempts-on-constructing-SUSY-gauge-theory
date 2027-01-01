import ChargeLimit.FermiDepth

/-! A four-dimensional product bound for the reciprocal squared momentum. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Propagator

open Matrix
open Dispersion (Phase Momentum Unitary Anti wave angle phase scalar symbol Joint)
variable {N : ℕ+} {cut : Lattice N} {k l : Lattice N} {z : Phase} {i : Fin 4}

variable {n : ℕ} [NeZero n] {x y : ZMod n}

lemma four (v : Fin 4 → ℝ) (h : ∀ i, 0 ≤ v i) :
    4 * (∏ i, Real.sqrt (v i)) ≤ ∑ i, v i^2 := by
  have hh (i j : Fin 4) : (Real.sqrt (v i)*Real.sqrt (v j))^2 = v i*v j := by
    rw [mul_pow,Real.sq_sqrt (h _),Real.sq_sqrt (h _)]
  rw [Fin.prod_univ_four,Fin.sum_univ_four]
  have he : 2 * (Real.sqrt (v 0)*Real.sqrt (v 1)) * (Real.sqrt (v 2)*Real.sqrt (v 3)) ≤
      v 0*v 1 + v 2*v 3 := by
    linarith only [sq_nonneg (Real.sqrt (v 0)*Real.sqrt (v 1)-Real.sqrt (v 2)*Real.sqrt (v 3)),
      hh 0 1,hh 2 3]
  linarith only [he,sq_nonneg (v 0-v 1),sq_nonneg (v 2-v 3)]

def box (k : Lattice N) := ∏ i, Real.sqrt (depth (k i))

lemma box_pos (k : Lattice N) : 0 < box k :=
  Finset.prod_pos fun i _ => Real.sqrt_pos.mpr (by exact_mod_cast depth_pos (k i))

lemma box_bound (k : Lattice N) : 4 * box k ≤ ∑ i, level (k i)^2 := by
  refine (four (fun i => (depth (k i):ℝ)) (fun _ => Nat.cast_nonneg _)).trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [← sq_abs (level _)]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (depth_le _) _

end ChargeLimit.Propagator
