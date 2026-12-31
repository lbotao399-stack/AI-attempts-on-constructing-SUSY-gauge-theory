import SeaDisk.Mean

/-! Monotone likelihood ratios compare the whole Taylor distribution at two nonnegative masses. -/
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

theorem cross_powers (p : 0 ≤ t) (q : t ≤ m) (h : i ≤ j) :
    t^j * m^i ≤ t^i * m^j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add,pow_add,mul_assoc,mul_comm (t^k),← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p q k)
    (mul_nonneg (pow_nonneg p _) (pow_nonneg (p.trans q) _))

theorem cross_weights (n : ℕ) [NeZero n] (β : ℝ) (p : 0 ≤ t) (q : t ≤ m) (h : i ≤ j) :
    probAt n β t j * probAt n β m i ≤ probAt n β t i * probAt n β m j := by
  simp only [probAt,weight,div_mul_div_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_mul_mul_comm,mul_mul_mul_comm ‖(sea n β).coeff i‖,mul_comm ‖(sea n β).coeff j‖]
  exact mul_le_mul_of_nonneg_left (cross_powers p q h) (by positivity)

theorem cross_signed (n : ℕ) [NeZero n] (β : ℝ) (p : 0 ≤ t) (q : t ≤ m)
    {F : ℕ → ℝ} (hf : Monotone F) (i j : ℕ) :
    0 ≤ (F j - F i) *
      (probAt n β t i * probAt n β m j - probAt n β t j * probAt n β m i) := by
  rcases le_total i j with h|h
  · exact mul_nonneg (sub_nonneg.mpr (hf h)) (sub_nonneg.mpr (cross_weights n β p q h))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf h))
      (sub_nonpos.mpr (cross_weights n β p q h))

#print axioms SeaDisk.cross_powers
#print axioms SeaDisk.cross_weights
#print axioms SeaDisk.cross_signed

end SeaDisk
end
