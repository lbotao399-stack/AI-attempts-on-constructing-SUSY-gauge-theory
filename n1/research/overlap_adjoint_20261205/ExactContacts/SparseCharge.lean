import LinkVolume.FiniteMoments
import BoundaryWords.PairAtSite

/-!
# The charge row has unit weight and the integrated bilinear costs one per pair
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Volume

open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 LatticeGap
open SeaDisk BoundaryWords ThermalWords TwistedVacuum PairedWords
open LatticeDag.BoundsSplit LatticeDag.Ordered LinkVolume
variable {tr : Trajectory} {i N j k m b : ℕ}
open XuGap.OriginalMeasure LatticeDag.Compact LatticeDag.Exchange
variable {n : ℕ} [NeZero n] {g : Geometry} {β C r t : ℝ}

theorem pair_count (n : ℕ) : pairCount n = 6 * n^4 := by
  have a := double_count n
  rw [slotCount_eq] at a
  omega

omit [NeZero n] in
theorem charge_row (i : Slot n) : weighted 1 (LatticeGap.row (charge i)) ≤ 1 := by
  obtain ⟨x,α,y⟩ := i
  rw [charge_site]
  apply (weighted_sum _ _ _).trans
  simp only [weighted_scale,bareField,weighted_letter,Real.sqrt_one,inv_one,mul_one]
  rw [XuGap.ActualMicroscopicRowsU01.chargeSpin_literal,Fin.sum_univ_four]
  fin_cases α <;> simp

omit [NeZero n] in
theorem charge_word (i : Slot n) : weighted 1 (rawPair i) ≤ 1 := by
  rw [rawPair]
  apply (weighted_mul _ _ _).trans
  rw [weighted_letter,Real.sqrt_one,inv_one,one_mul]
  exact charge_row _

theorem bilinear_price (n : ℕ) [NeZero n] :
    weighted 1 (bilinear n) ≤ pairCount n := by
  rw [SeaDisk.bilinear,weighted_scale]
  apply (mul_le_mul_of_nonneg_left ((weighted_sum _ _ _).trans
    (Finset.sum_le_sum fun i _ => charge_word i)) (norm_nonneg _)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,ThermalWords.slots]
  push_cast
  norm_num
  ring

theorem moment_price (n j : ℕ) [NeZero n] :
    weighted 1 (bilinear n ^ j) ≤ (pairCount n:ℝ)^j := by
  induction j with
  | zero => simp only [pow_zero,weighted_one,le_rfl]
  | succ j h =>
    rw [pow_succ,pow_succ _ j]
    exact (weighted_mul _ _ _).trans
      (mul_le_mul h (bilinear_price n) (weighted_pos _ _) (by positivity))

theorem factorial_price (n j : ℕ) [NeZero n] :
    weighted 1 (bilinear n ^ j) ≤ Real.exp 6 ^ (n^4) * (j.factorial:ℝ) := by
  apply (moment_price n j).trans
  apply ((div_le_iff₀ (by positivity : (0:ℝ) < j.factorial)).mp
    (Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg _) _)).trans_eq
  rw [pair_count,Nat.cast_mul,Nat.cast_ofNat,mul_comm (6:ℝ),Real.exp_nat_mul]

end ExactContacts.Volume
