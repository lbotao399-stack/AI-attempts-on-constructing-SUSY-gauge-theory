import SeaDisk.FugacityWeights
import SeaDisk.AverageCoefficients

/-! Both mass polynomials have nonnegative coefficients at finite volume, before division by the massless partition. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory Polynomial
open XuGap.OriginalMeasure XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open ThermalWords BoundaryWords
open XuGap.ActualU2GaugeMass XuGap.ActualU1SignScalarU01
open LatticeGap hiding Good
open LatticeDag.Compact LatticeDag.Exchange
variable {n : ℕ} [NeZero n] {U : Config n} {β m t r : ℝ}
variable {z : ℂ} {k d : ℕ} {A B : Op n}
open scoped ComplexOrder
variable {x : ℝ}
open Finset
variable {j : ℕ}

theorem source_bright (he : Even n) (β : ℝ) (U : Config n) : Bright (sourceDensity β U) := by
  rw [source_lift]
  exact (density_bright he _ _).lift _

theorem pair_nonnegative (he : Even n) (β : ℝ) (U : Config n) (h : j ≤ pairCount n) :
    0 ≤ pairWeight β U j := by
  have t := source_bright he β U j
  rw [source_coeff β U h] at t
  have b : (j.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have s : (0:ℂ) ≤ (j.factorial:ℂ) := Nat.cast_nonneg _
  simpa only [div_mul_cancel₀ _ b] using mul_nonneg t s

theorem sea_bright (he : Even n) (β : ℝ) : Bright (sea n β) :=
  bright_integral (density_degree β) (nodes n β) (density_bright he β)

theorem sea_constant (he : Even n) (β : ℝ) :
    0 ≤ denominator (n:=n) β 0 := by
  rw [← sea_zero,← coeff_zero_eq_eval_zero]
  exact sea_bright he β 0

theorem generating_lift (n : ℕ) [NeZero n] (β : ℝ) :
    generating n β = fugacityLift (pairCount n) (sea n β) * C (denominator (n:=n) β 0)⁻¹ := by
  apply mass_segment_ext
  intro t p _
  have e : 1+(t:ℂ) ≠ 0 := by exact_mod_cast (by linarith : (1:ℝ)+t ≠ 0)
  rw [combine_ratio n β e,eval_mul,lift_value (sea_degree n β) e,eval_C,div_eq_mul_inv,mul_assoc]

theorem generating_bright (he : Even n) (β : ℝ) : Bright (generating n β) := by
  rw [generating_lift]
  apply ((sea_bright he β).lift _).mul
  apply bright_C
  rw [axis_norm (sea_constant he β),← Complex.ofReal_inv]
  exact pos_real (inv_nonneg.mpr (norm_nonneg _))

#print axioms SeaDisk.source_bright
#print axioms SeaDisk.pair_nonnegative
#print axioms SeaDisk.sea_bright
#print axioms SeaDisk.sea_constant
#print axioms SeaDisk.generating_lift
#print axioms SeaDisk.generating_bright

end SeaDisk
end
