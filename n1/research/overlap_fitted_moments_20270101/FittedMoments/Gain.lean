import FittedMoments.Volume
import FittedMoments.Comparison

/-! Each comparison keeps the physical period outside the cutoff. One may take an arbitrary fixed number of two-step gains. -/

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

theorem paid_ladder (tr : Trajectory) (j t : ℕ) :
    ∀ᶠ i in atTop, ∀ᶠ N in atTop, scale tr N ^ (4*t) * sizeAt (regulator tr i N) j ≤
      sizeAt (regulator tr i N) (j+2*t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    filter_upwards [ih,paid_step tr (j+2*t)] with i h q
    filter_upwards [h,q] with N a b
    rw [show 4*(t+1) = 4+4*t by omega,show j+2*(t+1) = j+2*t+2 by omega,pow_add,mul_assoc]
    exact (mul_le_mul_of_nonneg_left a (pow_nonneg (scale_pos _ _).le _)).trans b

theorem gain (tr : Trajectory) (j k t : ℕ) :
    ∀ᶠ i in atTop, ∀ᶠ N in atTop, scale tr N ^ (4*t) * adjacent (regulator tr i N) j k ≤
      adjacent (regulator tr i N) (j+2*t) k := by
  filter_upwards [paid_ladder tr j t] with i g
  filter_upwards [g,available tr i (j+2*t+1)] with N h w
  have q := size_ladder (r:=regulator tr i N) (j:=j+1) (l:=j+2*t+1)
    w.1 w.2 (by omega) (by omega)
  unfold adjacent
  rw [mul_left_comm]
  exact mul_le_mul (pow_le_pow_left₀ (add_nonneg zero_le_one (size_nn _ _))
    (add_le_add_left q 1) k) h (mul_nonneg (pow_nonneg (scale_pos _ _).le _) (size_nn _ _))
      (pow_nonneg (add_nonneg zero_le_one (size_nn _ _)) _)

end FittedMoments

#print axioms FittedMoments.paid_ladder
#print axioms FittedMoments.gain
