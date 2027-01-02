import PathMaximum.Full

/-! Fubini on the same full path, with the original fine weight. The forcing event may depend on every field in the path. -/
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

include L hF forced in
theorem weighted {v : X → ℝ} (hv : Integrable v ρ) (hn : 0 ≤ v) :
    (∫ w in F, p w.1 w.2 * v w.1 ∂measure) ≤ Real.exp (-t) * ∫ x, v x ∂ρ := by
  let g := fun w : X × Y => p w.1 w.2 * v w.1
  have i : Integrable g measure := integrable_path L hv
  have d := i.indicator hF
  rw [← integral_indicator hF,integral_prod _ d,← integral_const_mul]
  refine integral_mono d.integral_prod_left (hv.const_mul _) fun x => ?_
  let s := (fun y => (x,y)) ⁻¹' F
  have hs : MeasurableSet s := hF.preimage (measurable_const.prodMk measurable_id)
  have e : (fun y => F.indicator g (x,y)) = s.indicator (fun y => p x y * v x) := by
    funext y
    by_cases a : (x,y) ∈ F
    · exact (Set.indicator_of_mem a _).trans (Set.indicator_of_mem (show y ∈ s from a)
        (fun y => p x y * v x)).symm
    exact (Set.indicator_of_notMem a _).trans (Set.indicator_of_notMem
      (show y ∉ s from a) (fun y => p x y * v x)).symm
  change (∫ y, F.indicator g (x,y) ∂μ) ≤ _
  rw [e,integral_indicator hs,integral_mul_const]
  exact mul_le_mul_of_nonneg_right (tail L F hF forced x) (hn x)

include L hF forced hf in
theorem marked :
    ‖∫ w in F, p w.1 w.2 • f w.1 ∂measure‖ ≤
      Real.exp (-t) * ∫ x, ‖f x‖ ∂ρ := by
  refine (norm_integral_le_integral_norm _).trans ?_
  refine le_trans (le_of_eq ?_) (weighted L F hF forced hf.norm (fun _ => norm_nonneg _))
  exact integral_congr_ae (Eventually.of_forall fun w => by
    dsimp only
    rw [norm_smul,Real.norm_of_nonneg (L.positive _ _)])

end
end XuGap.PathMaximum
#print axioms XuGap.PathMaximum.weighted
#print axioms XuGap.PathMaximum.marked
