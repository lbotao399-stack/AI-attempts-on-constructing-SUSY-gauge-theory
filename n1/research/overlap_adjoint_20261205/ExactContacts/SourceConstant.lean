import ExactContacts.SparseCharge

/-!
# A volume bound for simultaneous change of the numerator and denominator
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

theorem paired_price (n : ℕ) : (pairCount n:ℝ) ≤ 64^(n^4) := by
  have h : (pairCount n:ℝ) ≤ 2^pairCount n := by
    exact_mod_cast (Nat.lt_two_pow_self (n:=pairCount n)).le
  apply h.trans_eq
  rw [pair_count,pow_mul]
  norm_num

theorem prefactor {x : ℝ} (u : 1 ≤ C) (p : 1 ≤ x) (q : x ≤ C^(n^4)) :
    18*x*x*pairCount n ≤ (18*C*C*64)^(n^4) := by
  have a : (0:ℝ) ≤ x := zero_le_one.trans p
  have b : (18:ℝ) ≤ 18^(n^4) := le_self_pow₀ (by norm_num) (pow_ne_zero _ (NeZero.ne n))
  have c := zero_lt_one.trans_le u
  rw [mul_pow,mul_pow,mul_pow]
  exact mul_le_mul (mul_le_mul (mul_le_mul b q a (by positivity)) q a
    (by positivity)) (paired_price _) (by positivity) (by positivity)

theorem cost {x : ℝ} (u : 1 ≤ C) (p : 1 ≤ x) (q : x ≤ C^(n^4))
    (a : 0 ≤ r) (b : (18*C*C*64)^(n^4)*r ≤ 1) :
    6*x*(x*SeaDisk.loss (drift n 1 r)) ≤ (18*C*C*64)^(n^4)*r := by
  have f := mul_le_mul_of_nonneg_right (prefactor u p q) a
  have k := drift_nn n zero_lt_one a
  have m : 1 ≤ 18*x*x :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) p) p
  rw [SeaDisk.drift,div_one] at k ⊢
  rw [mul_assoc (18*x*x)] at f
  have v := Real.exp_le_exp.mpr ((le_mul_of_one_le_left k m).trans (f.trans b))
  have h : Real.exp (↑(pairCount n)*r) ≤ 3 := v.trans (by linarith [Real.exp_one_lt_d9])
  have y := zero_le_one.trans p
  apply le_trans _ f
  rw [SeaDisk.loss]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h k) y) (show 0 ≤ 6*x by positivity)).trans_eq
  ring

end ExactContacts.Volume
