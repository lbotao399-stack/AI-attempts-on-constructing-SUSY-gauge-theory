import SeaWidths.Length

/-! Arbitrary finite sums of continuous, field-dependent rows. The square-root bound retains unequal prices. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaWidths

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable {f w v : Family s}
variable {ι : Type*} (I : Finset ι) {x : ι → Family s}

include hs in
theorem length_zero : length s (0 : Family s) = 0 := by
  have h : Continuous (0 : Family s) := continuous_const
  simpa using length_scale hs 0 h

include hs in
theorem sum_bound (hx : ∀ i, Continuous (x i)) :
    length s (∑ i ∈ I, x i) ≤ ∑ i ∈ I, length s (x i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [length_zero hs]
  | @insert i J hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (triangle hs (hx i) (sum_cont J hx)).trans (add_le_add le_rfl ih)

include hs in
theorem sum_price (hx : ∀ i, Continuous (x i)) {d : ι → ℝ}
    (hd : ∀ i ∈ I, length s (x i) ≤ d i) :
    budget s (∑ i ∈ I, x i) ≤ (∑ i ∈ I, d i)^2 := by
  rw [← length_sq hs]
  exact pow_le_pow_left₀ (positive _ _) ((sum_bound hs I hx).trans
    (Finset.sum_le_sum hd)) 2

include hs in
theorem weighted (hx : ∀ i, Continuous (x i)) (c : ι → ℂ) {d : ι → ℝ}
    (hd : ∀ i ∈ I, budget s (x i) ≤ d i) :
    budget s (∑ i ∈ I, c i • x i) ≤ (∑ i ∈ I, ‖c i‖ * Real.sqrt (d i))^2 := by
  apply sum_price hs I (x:=fun i => c i • x i) (fun i => scale_cont _ (hx i))
  intro i hi
  rw [length_scale hs _ (hx i)]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hd i hi)) (norm_nonneg _)

#print axioms XuGap.SeaWidths.length_zero
#print axioms XuGap.SeaWidths.sum_bound
#print axioms XuGap.SeaWidths.sum_price
#print axioms XuGap.SeaWidths.weighted

end XuGap.SeaWidths
