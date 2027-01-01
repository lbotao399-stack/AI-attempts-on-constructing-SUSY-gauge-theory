import ChargeLimit.ModeBounds

/-! A telescoping square-root majorant for a finite half-power sum. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Propagator

open Matrix
open Dispersion (Phase Momentum Unitary Anti wave angle phase scalar symbol Joint)
variable {N : ℕ+} {cut : Lattice N} {k l : Lattice N} {z : Phase} {i : Fin 4}

variable {n : ℕ} [NeZero n] {x y : ZMod n}

def radial (j : ℕ) := (Real.sqrt ((j:ℝ)+1))⁻¹

lemma radial_pos (j : ℕ) : 0 < radial j := by unfold radial; positivity

lemma radial_step (j : ℕ) :
    radial j ≤ 2 * (Real.sqrt ((j:ℝ)+1) - Real.sqrt j) := by
  let x := Real.sqrt ((j:ℝ)+1)
  let y := Real.sqrt j
  have hx : 0 < x := by unfold x; positivity
  have he : x^2 = (j:ℝ)+1 := Real.sq_sqrt (by positivity)
  have hy : y^2 = (j:ℝ) := Real.sq_sqrt (by positivity)
  change x⁻¹ ≤ 2 * (x-y)
  rw [inv_le_iff_one_le_mul₀ hx]
  linarith only [he,hy,sq_nonneg (x-y)]

lemma radial_sum (m : ℕ) : (∑ j ∈ Finset.range m, radial j) ≤ 2 * Real.sqrt m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ]
    linarith only [ih,radial_step m]

end ChargeLimit.Propagator
