import XuGap.SpinFrame

/-!
# Linear combinations within one boost weight
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

variable {X} {r R j : ℝ} {m : ℕ}
    {D F Y : GapScale → ℝ → H →L[ℂ] H} {u : WeylPair}
variable {v : WeylPair} (T : SpinFrame X u v)

variable {T} {W : GapScale → ℝ → H →L[ℂ] H}
    (a : T.weight j D Y) (b : T.weight j F W)

include a b in
theorem SpinFrame.weight.add : T.weight j (D+F) (Y+W) := by
  intro e E c d i k hc hd hi hk wi wk
  exact SliceTurn.add (a e E) (b e E) hc hd hi hk wi wk

include a b in
theorem SpinFrame.weight.sub : T.weight j (D-F) (Y-W) := by
  intro e E c d i k hc hd hi hk wi wk
  exact SliceTurn.sub (a e E) (b e E) hc hd hi hk wi wk

include a in
theorem SpinFrame.weight.scale (z : ℂ) : T.weight j (z • D) (z • Y) := by
  intro e E c d i k hc hd hi hk wi wk
  exact SliceTurn.scale (a e E) z hc hd hi hk wi wk

#print axioms XuGap.SpinFrame.weight.add
#print axioms XuGap.SpinFrame.weight.sub
#print axioms XuGap.SpinFrame.weight.scale

end XuGap
