import BareBound.Finite

/-! Every fixed tree array yields an absolutely integrable retained-link word. A pointwise bound is needed here since Fubini alone would only give almost every array. -/
namespace XuGap.BareBound
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator
variable {n k : ℕ} [NeZero n] (β m : ℝ) (F : Config n → Fin k → Slot n → ℂ)

theorem everywhere {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (G : X → Config n) (hg : Measurable G)
    {B : Fin k → ℝ} (hF : ∀ i j, Measurable (fun A => F A i j))
    (b : ∀ A i j, ‖F A i j‖ ≤ B i)
    (d : ∀ A : Config n, ‖majoranaMatrix A m‖ ≤ max 1 |m|) :
    Integrable (fun x => (gaugeDensity β (G x) : ℂ) * fieldWord (G x) m k (F (G x))) μ := by
  have h := ((Complex.measurable_ofReal.comp
    (ActualU1GaugeContinuityU01.gaugeDensity_continuous (n:=n) β).measurable).mul
      (WeightedTree.word_measurable m hF)).comp hg
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (ActualU1GaugeContinuityU01.gaugeDensity_continuous (n:=n) β).continuousOn
  have hB : ∀ i, 0 ≤ B i := fun i =>
    (norm_nonneg _).trans (b (Classical.arbitrary _) i (Classical.arbitrary _))
  have ht := Finset.prod_nonneg (s:=Finset.univ) (fun i _ => hB i)
  apply Integrable.of_bound h.aestronglyMeasurable
    (((slotCount n).factorial * (max 1 |m|)^((slotCount n-k)/2) /
        (2^((slotCount n-k)/2) * ((slotCount n-k)/2).factorial)) * (C * ∏ i, B i))
  filter_upwards with x
  refine (envelope β m F (B:=fun _ => B) b d (G x)).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (hC _ (Set.mem_univ _)) ht) (by positivity)

end
end XuGap.BareBound
#print axioms XuGap.BareBound.everywhere
