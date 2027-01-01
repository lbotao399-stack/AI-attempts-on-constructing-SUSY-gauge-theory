import ChargeLimit.FlatDet.Estimate
import ChargeLimit.FlatDet.Ratio
import ChargeLimit.FlatCost.Physical

/-! The relative perturbation has both trace and Hilbert–Schmidt square of order total squared chord distance, uniformly on the closed mass interval. -/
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
open FlatCost (physical scaled length scaled_sq)
open Bulk (count)
variable {L : ℕ+} {W : GaugeField (N*2)}

def price (V : GaugeField N) := 10^21 * distance V

lemma price_nn (V : GaugeField N) : 0 ≤ price V :=
  mul_nonneg (by norm_num) (amount_nn V _)

lemma trace_cost (cut : Paper.Lattice N) (hv : Paper.Regular V) (hm : 0 ≤ m) (hl : m ≤ 1) :
    ‖Matrix.trace (diff cut V m)‖ ≤ price V := by
  have hh := (physical cut hv).test _ _ (Propagator.Free.one cut) (multiplier_clean cut hm hl)
  rw [Matrix.one_mul,norm_one,one_mul,← Matrix.mul_assoc,scaled_sq] at hh
  refine hh.trans ?_
  have hn : 0 ≤ distance V := amount_nn V _
  have hb := mul_le_mul_of_nonneg_left (multiplier_norm cut hm hl)
    (by positivity : (0:ℝ) ≤ 10^14 * distance V * 1153)
  unfold price
  linarith only [hb,hn]

lemma square_cost (cut : Paper.Lattice N) (hv : Paper.Regular V) (hm : 0 ≤ m) (hl : m ≤ 1) :
    hs (diff cut V m)^2 ≤ price V := by
  have hh := (physical cut hv).relative
  have ht : hs (diff cut V m) ≤ (scaled (FlatCost.length V):ℝ) * 1153 * 2 :=
    (Schatten.right _ _).trans (mul_le_mul hh (multiplier_norm cut hm hl)
      (norm_nonneg _) (by positivity))
  refine (pow_le_pow_left₀ (Schatten.nonneg _) ht 2).trans ?_
  rw [mul_pow,mul_pow,scaled_sq,price]
  have hn : 0 ≤ distance V := amount_nn V _
  linarith only [hn]

end ChargeLimit.FlatDet
