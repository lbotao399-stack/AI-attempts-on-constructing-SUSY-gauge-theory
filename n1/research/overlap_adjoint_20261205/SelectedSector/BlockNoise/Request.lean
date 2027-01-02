import BlockNoise.Vacuum

/-! A single transition carries the U01 massless numerator at every allowed rank and U02 vacuum. Order is fixed by the original request itself. The unmarked density has strictly positive real part at every coarse output. -/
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
def word (U : Config n) :=
  (gaugeDensity β U : ℂ)*fieldWord U masslessTuning q.degree (q.rows U)

include r in
theorem request_integrable :
    Integrable (word g e a ha β hβ q) (linkMeasure n) := by
  choose C hC using fun i => (r i).2
  exact BareBound.bounded β masslessTuning q.rows (B:=C) (fun i => (r i).1)
    (fun U i => hC i U) (BareBound.majorana masslessTuning)

include t r in
theorem marked :
    (∫ V, push P (word g e a ha β hβ q) V ∂linkMeasure m) =
      actualU1SourceNumerator _ q :=
  preserve P t _ (request_integrable g e a ha β hβ q r)

include t r in
theorem source :
    actualU1SourceFunctional _ q =
      (∫ V, push P (word g e a ha β hβ q) V ∂linkMeasure m) /
        Complex.ofReal (∫ V, push P (vacuum β masslessTuning) V ∂linkMeasure m) := by
  rw [marked P t g e a ha β hβ q r,vacuum_preserved P t]
  rfl

end
end XuGap.BlockNoise
#print axioms XuGap.BlockNoise.word
#print axioms XuGap.BlockNoise.request_integrable
#print axioms XuGap.BlockNoise.marked
#print axioms XuGap.BlockNoise.source
