import PathMaximum.Tail

/-! Check the unchanged complex word and the entire path jointly before exchanging integrals. -/
namespace XuGap.PathMaximum
noncomputable section
open scoped BigOperators

open MeasureTheory Filter
variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
variable {μ : Measure Y} {ν : Measure Z}
    {p a h : X → Y → ℝ} {q b k : Y → Z → ℝ}
variable [IsFiniteMeasure μ] (L : Law μ p a h)
    (F : Set (X × Y)) (hF : MeasurableSet F)
    {t : ℝ} (forced : ∀ w ∈ F, t ≤ h w.1 w.2)
variable {ρ : Measure X} [IsFiniteMeasure ρ]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} (hf : Integrable f ρ)
local notation "measure" => ρ.prod μ

include L hf in
omit [IsFiniteMeasure ρ] in
theorem integrable_path :
    Integrable (fun w : X × Y => p w.1 w.2 • f w.1) measure := by
  obtain ⟨C,c⟩ := L.bound
  have g := hf.comp_fst μ
  refine (g.norm.const_mul C).mono' (L.density.aestronglyMeasurable.smul
    g.aestronglyMeasurable) (Eventually.of_forall fun w => ?_)
  rw [norm_smul,Real.norm_of_nonneg (L.positive _ _)]
  exact mul_le_mul_of_nonneg_right (c _ _) (norm_nonneg _)

include L hf in
theorem full [CompleteSpace E] :
    (∫ w : X × Y, p w.1 w.2 • f w.1 ∂measure) = ∫ x, f x ∂ρ := by
  rw [integral_prod _ (integrable_path L hf)]
  simp_rw [integral_smul_const,L.mass,one_smul]

end
end XuGap.PathMaximum
#print axioms XuGap.PathMaximum.integrable_path
#print axioms XuGap.PathMaximum.full
