import ThermalWords.Threshold

/-! Two smoothing errors and one signed covariance bound at the same resolution. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
variable {u m β : ℝ} {U : Config n}
variable {L : Config n → ℝ} {f g : Config n → ℂ} {β' t : ℝ}
open LatticeDag.BoundsSplit LatticeDag.OneMap
variable {tr : Trajectory} {i N k : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}

theorem relative_cost {e a b r t x y : ℝ} (h : e ≤ a + b*y + x*t)
    (ha : a ≤ δ*r) (hb : b ≤ δ*r) (hx : x ≤ r+b) (ht : t ≤ δ) (hy : y ≤ B)
    (hr : 0 ≤ r) (hd : 0 ≤ δ) (h1 : δ ≤ 1) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) :
    e ≤ (δ*(B+3))*r := by
  have k : x ≤ 2*r := by nlinarith
  calc
    _ ≤ δ*r + (δ*r)*B + (2*r)*δ := h.trans (add_le_add
      (add_le_add ha (mul_le_mul hb hy hy0 (mul_nonneg hd hr)))
      ((mul_le_mul_of_nonneg_left ht hx0).trans (mul_le_mul_of_nonneg_right k hd)))
    _ = _ := by ring

theorem raw_error (he : Even n) (g : P ∈ Good n) (hd : 0 < δ) (h1 : δ ≤ 1)
    (hz : denominator (n:=n) β 0 ≠ 0)
    (hu : enoughTime β (δ*‖denominator (n:=n) β 0‖) P ≤ u)
    (hb : ‖thermalMean β' u 0 P‖ ≤ B) (hc : ‖insertion β β' u P‖ ≤ δ) :
    ‖linkRead β (sharpValue P 0) - denominator (n:=n) β 0 * thermalMean β' u 0 P‖ ≤
      (δ*(B+3))*‖denominator (n:=n) β 0‖ := by
  have hp := (enoughTime_nonneg _ _ _).trans hu
  obtain ⟨a,b⟩ := at_threshold (mul_pos hd (norm_pos_iff.mpr hz)) hu
  have q := norm_le_norm_add_norm_sub (denominator (n:=n) β 0) (linkRead β (emptyValue n u 0))
  rw [norm_sub_rev] at q
  exact relative_cost (signed_error he g β β' hp) a b
    (q.trans (add_le_add le_rfl (vacuum_error n β hp))) hc hb (norm_nonneg _) hd.le h1
    (norm_nonneg _) (norm_nonneg _)

#print axioms ThermalWords.relative_cost
#print axioms ThermalWords.raw_error

end ThermalWords
end
