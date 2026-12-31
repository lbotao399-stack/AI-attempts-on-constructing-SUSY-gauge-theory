import SeaDisk.Occupation

/-! The fraction captured by a finite number of massless Taylor coefficients has a comparison bound by the sea at half mass. -/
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

def lowOrders (n : ℕ) [NeZero n] (β m : ℝ) (d : ℕ) :=
  ∑ j ∈ (range (pairCount n+1)).filter (fun j => j ≤ d), probAt n β m j

theorem weight_step (n : ℕ) [NeZero n] (β : ℝ) (p : 0 ≤ m) (h : j ≤ d) :
    weight n β m j ≤ (2:ℝ)^d * weight n β (m/2) j := by
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h) (weight_nn n β (by positivity) j))
  rw [weight,weight,div_pow,mul_left_comm,mul_div_cancel₀ _ (by positivity : (2:ℝ)^j ≠ 0)]

theorem low_bound (hn : Even n) (β : ℝ) (p : 0 ≤ m) (d : ℕ) :
    lowOrders n β m d ≤ (2:ℝ)^d * ‖denominator (n:=n) β (m/2)‖ /
      ‖denominator (n:=n) β m‖ := by
  simp only [lowOrders,probAt,← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  have h : 0 ≤ m/2 := by positivity
  rw [← sea_sum hn β h,mul_sum]
  exact (sum_le_sum (fun j g => weight_step n β p (mem_filter.mp g).2)).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ =>
      mul_nonneg (by positivity) (weight_nn _ _ h _)))

#print axioms SeaDisk.lowOrders
#print axioms SeaDisk.weight_step
#print axioms SeaDisk.low_bound

end SeaDisk
end
