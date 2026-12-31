import SeaDisk.FromReference
import SeaDisk.Necessary

/-! A probability law on the number of globally ordered insertions in the massive sea. It uses the same finite-lattice gauge measure at every order. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix BigOperators ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open BoundaryWords ThermalWords PairedWords TwistedVacuum
variable {n : ℕ} [NeZero n] {i j : ℕ} {T R : Obs n}
variable {f g : Slot n → ℂ} {w : List (Slot n)} {k l r : ℕ}
open Polynomial Finset
variable {U : Config n} {z : ℂ} {β : ℝ}
open MeasureTheory XuGap.OriginalMeasure
open scoped ComplexOrder
variable {tr : Trajectory} {a m t u v : ℝ} {d b N : ℕ} {M : ℕ → ℝ}

def weight (n : ℕ) [NeZero n] (β m : ℝ) (j : ℕ) :=
  ‖(sea n β).coeff j‖ * m^j

def probAt (n : ℕ) [NeZero n] (β m : ℝ) (j : ℕ) :=
  weight n β m j / ‖denominator (n:=n) β m‖

theorem weight_nn (n : ℕ) [NeZero n] (β : ℝ) (p : 0 ≤ m) (j : ℕ) :
    0 ≤ weight n β m j := by
  unfold weight
  positivity

theorem prob_nn (n : ℕ) [NeZero n] (β : ℝ) (p : 0 ≤ m) (j : ℕ) :
    0 ≤ probAt n β m j :=
  div_nonneg (weight_nn _ _ p _) (norm_nonneg _)

theorem sea_sum (hn : Even n) (β : ℝ) (p : 0 ≤ m) :
    ∑ j ∈ range (pairCount n+1), weight n β m j = ‖denominator (n:=n) β m‖ := by
  rw [← sea_real,(sea_bright hn β).norm_eval (sea_degree n β) p]
  rfl

theorem prob_sum (hn : Even n) (p : 0 ≤ m) (e : denominator (n:=n) β m ≠ 0) :
    ∑ j ∈ range (pairCount n+1), probAt n β m j = 1 := by
  simp only [probAt,← Finset.sum_div,sea_sum hn β p,div_self (norm_ne_zero_iff.mpr e)]

theorem prob_zero (n : ℕ) [NeZero n] (β m : ℝ) :
    probAt n β m 0 = ‖denominator (n:=n) β 0‖ / ‖denominator (n:=n) β m‖ := by
  rw [probAt,weight,coeff_zero_eq_eval_zero,sea_zero,pow_zero,mul_one]

#print axioms SeaDisk.weight
#print axioms SeaDisk.probAt
#print axioms SeaDisk.weight_nn
#print axioms SeaDisk.prob_nn
#print axioms SeaDisk.sea_sum
#print axioms SeaDisk.prob_sum
#print axioms SeaDisk.prob_zero

end SeaDisk
end
