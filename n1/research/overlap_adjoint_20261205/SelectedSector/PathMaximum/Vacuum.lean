import PathMaximum.Marked

/-! The path law integrates to the original vacuum denominator. A first passage at any observed depth obeys a single normalized bound. -/
namespace XuGap.PathMaximum
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 MeasureTheory Filter
variable {n : ℕ} [NeZero n] {Y : Type} [MeasurableSpace Y] {μ : Measure Y}
    [IsFiniteMeasure μ] {p a h : Config n → Y → ℝ} (L : Law μ p a h)
    (F : Set (Config n × Y)) (hF : MeasurableSet F)
    {t : ℝ} (forced : ∀ w ∈ F, t ≤ h w.1 w.2)
    (lo : 2 ≤ n) (even : Even n) (β : ℝ)
local notation "Z" => Complex.re (denominator (n:=n) β masslessTuning)
local notation "vac" => BlockNoise.vacuum (n:=n) β masslessTuning
local notation "jointLaw" => Measure.prod (linkMeasure n) μ
variable (spacing : ℝ) (pos : 0 < spacing) (hβ : 0 ≤ β)
    (q : ActualU1FiniteSourceRequest ⟨⟨n,lo,even⟩,spacing,pos,β,hβ⟩)
    (rows : ∀ i, BareBound.BoundedRow (fun U => q.rows U i))
local notation "word" => BlockNoise.word lo even spacing pos β hβ q

include L in
theorem normalization :
    (∫ w, p w.1 w.2 * vac w.1 ∂jointLaw) = Z := by
  haveI := BlockNoise.finite n
  exact (full L (BlockNoise.vacuum_int β masslessTuning)).trans (BlockNoise.vacuum_total _ _)

include L hF forced lo even in
theorem massless :
    (∫ w in F, p w.1 w.2 * vac w.1 ∂jointLaw) / Z ≤ Real.exp (-t) := by
  haveI := BlockNoise.finite n
  apply (div_le_iff₀ (BareBound.zero_mass β lo even)).mpr
  have e := weighted L F hF forced (BlockNoise.vacuum_int β masslessTuning)
    (fun U => BareBound.vacuum_nonneg β masslessTuning U lo even le_rfl zero_le_one)
  rwa [BlockNoise.vacuum_total] at e

include L lo even in
theorem maximum (t : ℝ) :
    (∫ w in {w : Config n × Y | t ≤ h w.1 w.2}, p w.1 w.2 * vac w.1 ∂jointLaw) / Z ≤
      Real.exp (-t) :=
  massless L _ (event L t) (fun _ hw => hw) lo even β

end
end XuGap.PathMaximum
#print axioms XuGap.PathMaximum.normalization
#print axioms XuGap.PathMaximum.massless
#print axioms XuGap.PathMaximum.maximum
