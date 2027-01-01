import FittedMoments.Ladder

/-! At a late enough period each fixed two-step increase pays four powers of the inverse spacing. The cost of the order is absorbed by the physical side. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory
open LatticeGap LatticeDag LatticeDag.Ordered
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open OrderedIndex
open TwistedVacuum SeaDisk
open scoped ComplexOrder
open BoundaryWords ThermalWords PairedWords
open LatticeDag.Compact LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Xi
open LatticeGap.Xi
open OddVacuum
namespace FittedMoments

variable {tr : Trajectory} {i j k l : ℕ}

theorem volume_at (tr : Trajectory) (i N : ℕ) :
    (tr.size i N : ℝ)^4 = tr.side i ^ 4 * scale tr N ^ 4 := by
  rw [← mul_pow,scale,← div_eq_mul_inv,eq_div_iff (tr.a_pos N).ne' |>.mpr (tr.lattice_side i N)]

theorem reserve_at (tr : Trajectory) (j : ℕ) :
    ∀ᶠ i in atTop, ∀ᶠ N in atTop,
      ((j:ℝ)+2) * (scale tr N)^4 ≤ capacity (tr.size i N) - j := by
  filter_upwards [tr.side_lim.eventually (eventually_ge_atTop 1),
    tr.side_lim.eventually (eventually_ge_atTop ((199/12:ℝ)*(2*(j:ℝ)+2)))] with i a h
  have s : tr.side i ≤ tr.side i ^ 4 := by
    simpa only [pow_one] using pow_le_pow_right₀ a (by decide : 1 ≤ (4:ℕ))
  have e : (2*(j:ℝ)+2) ≤ 12/199 * tr.side i^4 := by linarith
  filter_upwards [scale_ge tr 1] with N q
  have b := one_le_pow₀ q (n:=4)
  rw [capacity,volume_at]
  linarith only [mul_le_mul_of_nonneg_right e (zero_le_one.trans b),
    mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) j)]

theorem paid_step (tr : Trajectory) (j : ℕ) :
    ∀ᶠ i in atTop, ∀ᶠ N in atTop,
      scale tr N ^ 4 * sizeAt (regulator tr i N) j ≤ sizeAt (regulator tr i N) (j+2) := by
  filter_upwards [reserve_at tr j] with i g
  filter_upwards [g,available tr i j] with N a q
  simp only [sizeAt,SeaDisk.relative,Polynomial.coeff_C_mul,norm_mul,norm_inv]
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have e := (mul_le_mul_of_nonneg_right a (norm_nonneg _)).trans (sea_step q.1 (tr.β i N) j)
  rw [mul_assoc] at e
  exact le_of_mul_le_mul_left e (by positivity)

end FittedMoments

#print axioms FittedMoments.volume_at
#print axioms FittedMoments.reserve_at
#print axioms FittedMoments.paid_step
