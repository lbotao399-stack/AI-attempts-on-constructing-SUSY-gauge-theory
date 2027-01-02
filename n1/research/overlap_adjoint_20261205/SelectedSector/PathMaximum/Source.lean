import PathMaximum.Vacuum

/-! All ordered words use the same complete history and unchanged denominator, even on fields with zero vacuum density. -/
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

include L rows in
theorem undivided :
    (∫ w, p w.1 w.2 • word w.1 ∂jointLaw) = actualU1SourceNumerator _ q := by
  haveI := BlockNoise.finite n
  exact full L (BlockNoise.request_integrable lo even spacing pos β hβ q rows)

include L rows in
theorem normalized :
    actualU1SourceFunctional _ q = (∫ w, p w.1 w.2 • word w.1 ∂jointLaw) /
        Complex.ofReal (∫ w, p w.1 w.2 * vac w.1 ∂jointLaw) := by
  rw [undivided L lo even β spacing pos hβ q rows,normalization L β,BareBound.denominator_cast]
  rfl

include L hF forced rows in
theorem source :
    ‖(∫ w in F, p w.1 w.2 • word w.1 ∂jointLaw) /
        denominator (n:=n) β masslessTuning‖ ≤
      Real.exp (-t) * (∫ U, ‖word U‖ ∂linkMeasure n) / Z := by
  haveI := BlockNoise.finite n
  have hn := BareBound.zero_mass β lo even
  rw [norm_div,← BareBound.denominator_cast,Complex.norm_real,Real.norm_of_nonneg hn.le]
  exact div_le_div_of_nonneg_right
    (marked L F hF forced (BlockNoise.request_integrable lo even spacing pos β hβ q rows)) hn.le

end
end XuGap.PathMaximum
#print axioms XuGap.PathMaximum.undivided
#print axioms XuGap.PathMaximum.normalized
#print axioms XuGap.PathMaximum.source
