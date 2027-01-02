import BareBound.Disintegrate

/-! Bind the fixed regulator, arbitrary bounded Borel ordered requests and a strictly positive unchanged denominator in the original U1 source functional. The numerator is integrated before division, even on singular fields. -/
namespace XuGap.BareBound
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 MeasureTheory
open TreePaths (edges slice haar retained)
open WeightedTree (reading partition)
variable {l p : ℕ} [NeZero l] [NeZero p] (σ : Site p → Equiv.Perm (Fin 4))
    (odd : l = 2*(l/2)+1)
    (g : 2 ≤ l*p) (e : Even (l*p)) (a : ℝ) (ha : 0 < a) (β : ℝ) (hβ : 0 ≤ β)
    (q : ActualU1FiniteSourceRequest ⟨⟨l*p,g,e⟩,a,ha,β,hβ⟩)
    (hf : ∀ i j, Measurable (fun U => q.rows U i j))
    {B : Fin q.degree → ℝ} (b : ∀ A i j, ‖q.rows A i j‖ ≤ B i)

include odd hf b in
theorem source :
    Integrable (reading β masslessTuning σ q.rows) (WeightedTree.law σ l) ∧
    (∀ t, Integrable (fun v => reading β masslessTuning σ q.rows (t,v))
      (haar (retained (edges σ l)))) ∧
    (∀ v, Integrable (fun t => reading β masslessTuning σ q.rows (t,v)) (haar (edges σ l))) ∧
    0 < (∫ v, partition β masslessTuning (slice (edges σ l) v)
      ∂haar (retained (edges σ l))).re ∧
    actualU1SourceFunctional _ q =
      (∫ t, ∫ v, reading β masslessTuning σ q.rows (t,v)
        ∂haar (retained (edges σ l)) ∂haar (edges σ l)) /
      (∫ v, partition β masslessTuning (slice (edges σ l) v) ∂haar (retained (edges σ l))) ∧
    actualU1SourceFunctional _ q =
      (∫ v, ∫ t, reading β masslessTuning σ q.rows (t,v)
        ∂haar (edges σ l) ∂haar (retained (edges σ l))) /
      (∫ v, partition β masslessTuning (slice (edges σ l) v) ∂haar (retained (edges σ l))) := by
  have w := both σ odd β masslessTuning q.rows hf b (majorana masslessTuning)
  refine ⟨w.1,fixed_tree σ odd β _ q.rows hf b (majorana _),
    fixed_retained σ odd β _ q.rows hf b (majorana _),
    (slice_positive σ odd β masslessTuning g e le_rfl zero_le_one).1,?_⟩
  rw [← w.2.1,← w.2.2,(slice_vacuum σ odd β masslessTuning).2]
  exact ⟨rfl,rfl⟩

include hf b in
theorem source_bound :
    ‖actualU1SourceFunctional _ q‖ ≤
      ((slotCount (l*p)).factorial /
        (2^((slotCount (l*p)-q.degree)/2) * ((slotCount (l*p)-q.degree)/2).factorial)) *
      ((∫ A, gaugeDensity β A ∂linkMeasure (l*p)) * ∏ i, B i) /
      (actualU1VacuumDenominator ⟨⟨l*p,g,e⟩,a,ha,β,hβ⟩).re := by
  change ‖numerator β masslessTuning q.degree q.rows / denominator (n:=l*p) β masslessTuning‖ ≤ _
  have z := zero_mass β g e
  have y : ‖denominator (n:=l*p) β masslessTuning‖ = (denominator (n:=l*p) β masslessTuning).re :=
    (congrArg norm (denominator_cast (n:=l*p) β masslessTuning)).symm.trans
      ((Complex.norm_real _).trans (Real.norm_of_nonneg z.le))
  rw [norm_div,y]
  apply div_le_div_of_nonneg_right _ z.le
  have t := bounded_price β masslessTuning q.rows hf b (majorana masslessTuning)
  have a' : ∀ A : Config (l*p), ‖gaugeDensity β A‖ = gaugeDensity β A :=
    fun A => Real.norm_of_nonneg (ActualU2GaugeMass.gauge_density_nonnegative β A)
  simpa [masslessTuning,a'] using t

end
end XuGap.BareBound
#print axioms XuGap.BareBound.source
#print axioms XuGap.BareBound.source_bound
