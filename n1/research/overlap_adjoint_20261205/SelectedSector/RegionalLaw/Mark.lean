import RegionalLaw.Vacuum

/-! The same transition acts on all ordered U01 requests at the original spacing and coupling. Keep the undivided incoming word and the unchanged positive denominator through integration. -/
namespace XuGap.RegionalLaw
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 MeasureTheory Filter
open BlockNoise (push Transition)
open WilsonMoment (test test_cont compact_int)
open PhysicalComparison (energy)
open PatchGap (Plaquette)
variable {n m : ℕ} (P : Config n → Config m → ℝ) (law : Transition P)
variable [NeZero n] [NeZero m]
    {I : Finset (Plaquette n)} {O : Finset (Plaquette m)}
    {a b c : ℝ}
variable {d : ℕ} {A B H : ℝ}
variable (x : Run d P I O H A B)
    {r : ℝ} (hr : 0 ≤ r) (rh : r ≤ H)
    (event : Set (Config m)) (he : MeasurableSet event)
    {z : ℝ} (force : ∀ V ∈ event, z ≤ energy V O)
variable (lo : 2 ≤ n) (even : Even n) (β : ℝ)
local notation "Z" => Complex.re (denominator (n:=n) β masslessTuning)
local notation "vac" => BlockNoise.vacuum (n:=n) β masslessTuning
variable (spacing : ℝ) (pos : 0 < spacing) (hβ : 0 ≤ β)
    (q : ActualU1FiniteSourceRequest ⟨⟨n,lo,even⟩,spacing,pos,β,hβ⟩)
    (rows : ∀ i, BareBound.BoundedRow (fun U => q.rows U i))
local notation "word" => BlockNoise.word lo even spacing pos β hβ q

include x rows in
theorem total :
    Complex.ofReal (∫ V, push P vac V ∂linkMeasure m) = denominator (n:=n) β masslessTuning ∧
    (∫ V, push P word V ∂linkMeasure m) = actualU1SourceNumerator _ q ∧
    actualU1SourceFunctional _ q =
      (∫ V, push P word V ∂linkMeasure m) /
        Complex.ofReal (∫ V, push P vac V ∂linkMeasure m) := by
  have c := (estimate x).chain
  exact ⟨(BlockNoise.original_vacuum P lo even c β).2,
    (BlockNoise.original_request P lo even spacing pos β hβ q rows c).2.2⟩

include x hr rh he force rows in
theorem source :
    ‖(∫ V in event, push P word V ∂linkMeasure m) /
        denominator (n:=n) β masslessTuning‖ ≤
      Real.exp (r*(B-z)) * (∫ U, ‖word U‖ * test (r*A) I U ∂linkMeasure n) / Z := by
  have hn := BareBound.zero_mass β lo even
  rw [norm_div,← BareBound.denominator_cast,Complex.norm_real,Real.norm_of_nonneg hn.le]
  refine div_le_div_of_nonneg_right ?_ hn.le
  exact (norm_integral_le_integral_norm _).trans (signed P x hr rh event he force _
    (BlockNoise.request_integrable lo even spacing pos β hβ q rows))

end
end XuGap.RegionalLaw
#print axioms XuGap.RegionalLaw.total
#print axioms XuGap.RegionalLaw.source
