import ChargeLimit.FlatDet.Vacuum

/-! The upper price is independent of the mass down to zero. At positive mass the reverse price grows at most logarithmically. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FlatDet

open Matrix
open Schatten (hs)
open Propagator (green flat Clean)
variable {n : Type} [Fintype n] [DecidableEq n] {A B E F U : Matrix n n ℂ}
  {x y t a b m : ℝ} {N : ℕ+} {cut : Paper.Lattice N} {V : GaugeField N}
open FlatGauge (distance amount_nn)
open FlatCost (physical scaled scaled_sq)
open Bulk (count)
variable {L : ℕ+} {W : GaugeField (N*2)}

theorem vacuum_upper (cut : Paper.Lattice N) (hv : Paper.Regular V) (hm : 0 ≤ m) (hl : m ≤ 1) :
    vacuum cut V m ≤ Real.exp (price V) * reference cut m := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.exp_pos _).le (reference_nn _ _))
  rw [← relative_square cut hv hm hl,mul_pow,sq (Real.exp _),← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact (upper_price (trace_cost cut hv hm hl) (square_cost cut hv hm hl)).trans
    (Real.exp_le_exp.mpr (by linarith only [price_nn V]))

theorem vacuum_lower (cut : Paper.Lattice N) (hv : Paper.Regular V) (hm : 0 < m) (hl : m ≤ 1) :
    Real.exp (-(tax m * price V)) * reference cut m ≤ vacuum cut V m := by
  obtain ⟨G,hg,ht⟩ := reverse cut hv hm hl
  refine le_of_sq_le_sq ?_ (vacuum_nn _ _ _)
  rw [← relative_square cut hv hm.le hl,mul_pow,sq (Real.exp _),← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  refine le_trans (Real.exp_le_exp.mpr ?_) (lower_price hm hg ht
    (trace_cost cut hv hm.le hl) (square_cost cut hv hm.le hl))
  have hu : 1 ≤ tax m := (by norm_num : (1:ℝ) ≤ 2).trans (le_add_of_nonneg_right (by positivity))
  linarith only [mul_le_mul_of_nonneg_right hu (price_nn V)]

end ChargeLimit.FlatDet
