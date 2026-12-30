import SeaWidths.Criterion

/-! One coefficient budget per actual root with arbitrary repeated labels. Local prices may depend on each entry. -/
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
variable {k : ι → Label s.reference.geometry.n}

include hs in
theorem from_prices (hx : ∀ i, Continuous (x i)) (h : ∀ i ∈ I, Rooted (k i) (x i))
    {p : ι → ℝ} (hp : ∀ i ∈ I, budget s (x i) ≤ p i)
    {C : ℝ} (hr : ∀ a ∈ I.image k, (∑ i ∈ I.filter (fun i => k i = a), p i) ≤ C)
    (c : ι → ℂ) :
    budget s (∑ i ∈ I, c i • x i) ≤ C * ∑ i ∈ I, ‖c i‖^2 := by
  refine (grouped_le hs I hx h c hp).trans (row_bound ?_ _)
  intro a ha
  refine le_trans (Finset.sum_le_sum ?_) (hr a ha)
  intro i hi
  exact (Real.sq_sqrt ((budget_nonneg hs _).trans (hp i (Finset.mem_filter.mp hi).1))).le

theorem from_count {n : ℕ} [NeZero n] (key : ι → Label n)
    {M : ℕ} (hm : ∀ a ∈ I.image key, (I.filter (fun i => key i = a)).card ≤ M)
    {p : ι → ℝ} {A : ℝ} (ha : 0 ≤ A) (hp : ∀ i ∈ I, p i ≤ A) :
    ∀ a ∈ I.image key, (∑ i ∈ I.filter (fun i => key i = a), p i) ≤ M*A := by
  intro a h
  refine le_trans (Finset.sum_le_sum (s:=I.filter (fun i => key i = a))
    (fun i hi => hp i (Finset.mem_filter.mp hi).1)) ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm a h) ha

include hs in
theorem repeated (hx : ∀ i, Continuous (x i)) (h : ∀ i ∈ I, Rooted (k i) (x i))
    {M : ℕ} (hm : ∀ a ∈ I.image k, (I.filter (fun i => k i = a)).card ≤ M)
    {A : ℝ} (ha : 0 ≤ A) (hp : ∀ i ∈ I, budget s (x i) ≤ A) (c : ι → ℂ) :
    budget s (∑ i ∈ I, c i • x i) ≤ M*A*(∑ i ∈ I, ‖c i‖^2) :=
  from_prices hs I hx h (fun _ _ => le_rfl) (from_count I k hm ha hp) c

#print axioms XuGap.SeaWidths.from_prices
#print axioms XuGap.SeaWidths.from_count
#print axioms XuGap.SeaWidths.repeated

end XuGap.SeaWidths
