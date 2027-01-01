import ChargeLimit.FlatDet.Spectrum

/-! The sum of squared singular-value displacements is dominated by the Hilbert–Schmidt square of the matrix displacement. -/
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

variable {H : FieldOp N} {s : Component N → ℝ}

lemma trace_delta (H : FieldOp N) :
    (Matrix.trace (1+H)).re = Fintype.card (Component N) + (Matrix.trace H).re := by
  rw [Matrix.trace_add,Matrix.trace_one,Complex.add_re,Complex.natCast_re]

lemma sum_lower (h : (Matrix.trace (1+H)).re ≤ ∑ i, s i) :
    (Matrix.trace H).re ≤ ∑ i, (s i - 1) := by
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  rw [trace_delta] at h
  linarith only [h]

theorem displacement (h : (Matrix.trace (1+H)).re ≤ ∑ i, s i)
    (ht : (∑ i, s i ^ 2) = Pressure.size (1+H)) :
    ∑ i, (s i - 1)^2 ≤ hs H ^ 2 := by
  simp only [sub_sq,mul_one,one_pow,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,ht]
  rw [trace_delta] at h
  linarith only [h,Relative.shifted_square H]

omit [DecidableEq n] in
lemma price_le (s : n → ℝ) (hm : 0 < m) (hl : ∀ i, m ≤ s i) :
    ∑ i, (s i - 1) - tax m * (∑ i, (s i - 1)^2) ≤ Real.log (∏ i, s i) := by
  rw [Real.log_prod (fun i _ => (hm.trans_le (hl i)).ne'),Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => log_lower hm (hl i)

end ChargeLimit.FlatDet
