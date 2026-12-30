import SelectedSector.BraSeries
import TwistDensity

/-! Keep the factorial at every order of the ordered word
expansion. The bound also holds for the empty truncation. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open MagneticGrid
open ActualFiniteSU2OverlapU01 (Config)
variable {n : ℕ} [NeZero n] {U : Config n} {D B : ℝ} {d : Band U B}
    {m : ℕ} {Z : Reading d m}

omit [NeZero n] in
theorem flat_series_cost (r : ℝ) (P : WordSum n) (l : ℕ) :
    1 + wordCost r (extraSeries P l) =
      ∑ k ∈ Finset.range (l+1), wordCost r P ^ k / (k.factorial:ℝ) := by
  induction l with
  | zero => simp [wordCost,extraSeries]
  | succ l ih =>
    rw [Finset.sum_range_succ,←ih,series_cost,add_assoc,div_eq_mul_inv,mul_comm _ ((↑_ : ℝ)⁻¹)]

omit [NeZero n] in
theorem flat_series_bound {r : ℝ} (hr : 0 ≤ r) (P : WordSum n) (l : ℕ) :
    wordCost r (extraSeries P l) ≤ Real.exp (wordCost r P) - 1 := by
  rw [le_sub_iff_add_le,add_comm,flat_series_cost]
  have h := bra_factorial (wordCost r P)
  exact (h.summable.sum_le_tsum (Finset.range (l+1)) (fun k _ =>
    div_nonneg (pow_nonneg (wordCost_pos hr P) k) (by positivity))).trans_eq h.tsum_eq

theorem flat_real_bound (q : FlatControl d D) (o : Ordered Z) (P : WordSum n) (l : ℕ) :
    Z.D.det.re * (2 - Real.exp (wordCost (vacuumRadius d D) P)) ≤ (vacuumPart Z P l).re := by
  have a := (vacuum_sum q o (extraSeries P l)).trans
    (mul_le_mul_of_nonneg_left (flat_series_bound (vacuumRadius_pos q) P l)
      (determinant_nonnegative o))
  rw [vacuum_split q o,Complex.add_re]
  linarith only [(neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans a)]

theorem flat_floor (q : FlatControl d D) (o : Ordered Z) {P : WordSum n} (l : ℕ)
    {w : ℝ} (h : wordCost (vacuumRadius d D) P ≤ w) (hw : w < Real.log 2) :
    flatVolume n * (2 - Real.exp w) ≤ (vacuumPart Z P l).re := by
  have hp := Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 2) |>.mp hw
  exact (mul_le_mul (flat_ordered q.floor o).2.2
    (sub_le_sub_left (Real.exp_le_exp.mpr h) 2) (sub_nonneg.mpr hp.le)
    (determinant_nonnegative o)).trans (flat_real_bound q o P l)

#print axioms XuGap.SelectedSector.flat_series_cost
#print axioms XuGap.SelectedSector.flat_series_bound
#print axioms XuGap.SelectedSector.flat_real_bound
#print axioms XuGap.SelectedSector.flat_floor
end XuGap.SelectedSector
