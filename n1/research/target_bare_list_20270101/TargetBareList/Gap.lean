import TargetBareList.Statements
import GapAverage.OneInputs

/-!
# The mass gap beside the list with one bare presentation

The clauses of the gap are those of `OneArray.Gap`, asked for the one presentation. A repackaging: **no clause is new, and none is proved here.** They speak only about `o`, `W'`, `j`, `d`, `δ`, `z`, `y` of a `LimitData`. The passage to another presentation (`TargetBareTransport.limitData`) keeps all of these and changes only the map from the raw labels to the labels of the limit.
-/

noncomputable section
namespace TargetBareList
open Complex Filter Matrix MeasureTheory Set TargetReconstruction
open scoped Topology ComplexConjugate

/-- **OPEN, not proved.** The clauses of the gap for every limit that the array allows, where the energy density is not positive. -/
def Presented.Gap {K : References} {c : Paper.SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ} {e : ℕ → ℝ} (a : Presented K c p N β e) : Prop :=
  ∀ φ ψ S W, StrictMono φ → StrictMono ψ → a.X.CutoffLimit c β φ S → PeriodLimit ψ S W →
    ∃ (ℓ : ℝ) (t : ℕ → ℕ), StrictMono t ∧ Tendsto (fun i => e (ψ (t i))) atTop (𝓝 ℓ) ∧
      (ℓ ≤ 0 → ∃ Y : LimitData a.X W, Nonempty (GapAverage.GapClauses Y.o (pointsOf Y.W') Y.j Y.d Y.δ Y.z Y.y))

/-- **Closed: with the clauses of the gap the new list asks no more than the old one**, if the reference there is an allowed one. -/
def GapAsksNoMore : Prop :=
  ∀ (K : References) (I : OneInputs fun a => (a.Products ∧ a.Gap) ∧ K a.ref), ∃ J : BareListInputs K fun a => a.Gap, J.P = I.P

/-- **The mass gap from the new list and the clauses of the gap.** Conditional. -/
def GapFromBareList : Prop :=
  ∀ K : References, Nonempty (BareListInputs K fun a => a.Gap) → GapFromTarget.SuperYangMillsWithGap

end TargetBareList
