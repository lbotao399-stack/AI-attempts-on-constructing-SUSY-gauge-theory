import Su2Construction.DressCut

/-! Operator error on the entire degree filtration. The denominator
and the original gauge integration remain fixed. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000

open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied

variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}

variable {d : ℕ} {A B : r.gaugeConfig → Op r.geometry.n} {b : ℝ}


theorem dress_contraction (h : finiteTest r μ P) :
    finiteTest r μ (dressSource r overlap P) ∧
    testNorm r μ (dressSource r overlap P) ≤ testNorm r μ P := by
  obtain ⟨s,hs⟩ := h
  refine ⟨⟨_,contracted_cost (overlap_bound r) hs⟩,?_⟩
  rw [← one_mul (testNorm r μ P)]
  apply le_test_mul ⟨s,hs⟩ zero_le_one
  intro t ht
  rw [one_mul]
  exact presentation_bounds (contracted_cost (overlap_bound r) ht)

theorem finiteTest.neg (h : finiteTest r μ P) : finiteTest r μ (-P) := by
  obtain ⟨_,a⟩ := h
  exact ⟨_,a.neg⟩

theorem test_neg (h : finiteTest r μ P) : testNorm r μ (-P) = testNorm r μ P := by
  simpa using test_smul h (-1)

theorem test_sub_le (h : finiteTest r μ P) (g : finiteTest r μ Q) :
    testNorm r μ (P-Q) ≤ testNorm r μ P + testNorm r μ Q := by
  rw [sub_eq_add_neg,← test_neg g]
  exact test_triangle h g.neg

theorem dress_difference (h : finiteTest r μ P) (hd : degreeAtMost r d P) (p : ℕ) :
    finiteTest r μ (dressSource r (partialOverlap p) P) ∧
    testNorm r μ (dressSource r overlap P - dressSource r (partialOverlap p) P) ≤
      ((1+256*(1023/1024:ℝ)^p)^d - 1) * testNorm r μ P ∧
    testNorm r μ (dressSource r (partialOverlap p) P) ≤
      (1+256*(1023/1024:ℝ)^p)^d * testNorm r μ P := by
  let b : ℝ := 1+256*(1023/1024:ℝ)^p
  let X := dressSource r overlap P
  let Y := dressSource r (partialOverlap p) P
  have he : MatrixBound r (overlap-partialOverlap p) (b-1) := by
    dsimp only [b]
    rw [add_sub_cancel_left]
    exact tail_bound r p
  have hc (s : ℝ) (hs : Presentation r μ P s) : Presentation r μ (X-Y) ((b^d-1)*s) := by
    refine (difference_cut_cost (overlap_bound r) (partial_bound r p) he hs d).agree ?_
    intro U hu
    simp only [X,Y,Pi.sub_apply,dressSource,hd U hu]
  have hn : 0 ≤ b^d-1 := sub_nonneg.mpr (one_le_pow₀ (sub_nonneg.mp he.nonneg))
  have hh : testNorm r μ (X-Y) ≤ (b^d-1)*testNorm r μ P :=
    le_test_mul h hn (fun s hs => presentation_bounds (hc s hs))
  have fg : finiteTest r μ (X-Y) := by
    obtain ⟨s,hs⟩ := h
    exact ⟨_,hc s hs⟩
  obtain ⟨fx,hx⟩ := dress_contraction h
  have hy : Y = X-(X-Y) := (sub_sub_cancel X Y).symm
  refine ⟨?_,hh,?_⟩
  · change finiteTest r μ Y
    rw [hy]
    exact fx.sub fg
  change testNorm r μ Y ≤ b^d * testNorm r μ P
  rw [hy]
  exact (test_sub_le fx fg).trans
    ((add_le_add hx hh).trans_eq (by ring))

theorem dress_chart_norm (hp : 0 < μ) (h : finiteTest r μ P)
    (hd : degreeAtMost r d P) (p : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    testNorm r μ (chart r z (dressSource r overlap P) -
      chart r z (dressSource r (partialOverlap p) P)) ≤
    contactCost μ d * (((1+256*(1023/1024:ℝ)^p)^d - 1) * testNorm r μ P) :=
  (chart_difference hp z hz (dress_contraction h).1 (dress_difference h hd p).1
    (hd.dress _) (hd.dress _)).trans
      (mul_le_mul_of_nonneg_left (dress_difference h hd p).2.1 (cost_nonneg hp.le d))

end XuGap.Su2Construction
end
