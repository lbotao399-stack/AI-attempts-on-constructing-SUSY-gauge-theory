import BlockNoise.Chain

/-! At every positive depth use one and the same composed transition for the interacting vacuum and all ordered requests. The norm estimate has constant one for the whole depth. -/
namespace XuGap.BlockNoise
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851
open ActualRepairReferenceMeasurable851 MeasureTheory
variable {n m : ℕ} (P : Config n → Config m → ℝ)
variable [NeZero n] (t : Transition P) (g : 2 ≤ n) (e : Even n)
    (a : ℝ) (ha : 0 < a) (β : ℝ) (hβ : 0 ≤ β)
    (q : ActualU1FiniteSourceRequest ⟨⟨n,g,e⟩,a,ha,β,hβ⟩)
    (r : ∀ i, BareBound.BoundedRow (fun U => q.rows U i))

variable {d : ℕ} (x : Chain d P)

include x g e in
theorem original_vacuum (β : ℝ) :
    (∀ V, 0 < push P (vacuum β masslessTuning) V) ∧
    Complex.ofReal (∫ V, push P (vacuum β masslessTuning) V ∂linkMeasure m) =
      denominator (n:=n) β masslessTuning :=
  ⟨vacuum_pos P (chain x) β masslessTuning g e le_rfl zero_le_one,
    vacuum_preserved P (chain x) β masslessTuning⟩

include x r in
theorem original_request :
    Continuous (push P (word g e a ha β hβ q)) ∧
    (∫ V, ‖push P (word g e a ha β hβ q) V‖ ∂linkMeasure m) ≤
      (∫ U, ‖word g e a ha β hβ q U‖ ∂linkMeasure n) ∧
    (∫ V, push P (word g e a ha β hβ q) V ∂linkMeasure m) = actualU1SourceNumerator _ q ∧
    actualU1SourceFunctional _ q =
      (∫ V, push P (word g e a ha β hβ q) V ∂linkMeasure m) /
        Complex.ofReal (∫ V, push P (vacuum β masslessTuning) V ∂linkMeasure m) :=
  ⟨regular P (chain x) _ (request_integrable g e a ha β hβ q r),
   contract P (chain x) _ (request_integrable g e a ha β hβ q r),
   marked P (chain x) g e a ha β hβ q r,source P (chain x) g e a ha β hβ q r⟩

end
end XuGap.BlockNoise
#print axioms XuGap.BlockNoise.original_vacuum
#print axioms XuGap.BlockNoise.original_request
