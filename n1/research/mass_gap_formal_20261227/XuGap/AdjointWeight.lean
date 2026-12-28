import XuGap.AdjointTurn

/-!
# Uniformity of both adjoint variations in the changing energy units
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

variable {X} {e : GapScale} {r R : ℝ} {p : Bool} {D Y : ℝ → H →L[ℂ] H}
   {m : ℕ} {C : ℝ}
variable {u v : WeylPair} {j : ℝ} {B W : ℝ → H →L[ℂ] H}
open ContinuousLinearMap
variable {A : LorentzAction S L} {g : L} {z : ℂ} {c : ℝ}

def reverseScales (D : GapScale → ℝ → H →L[ℂ] H) (e : GapScale) := adjointSlice (D e)

variable {F G : GapScale → ℝ → H →L[ℂ] H}

theorem InnerSlices.reverse (h : InnerSlices X r u F) : InnerSlices X r u (reverseScales F) := by
  constructor
  · apply (h.right.reverse.scale (-Complex.I)).congr
    intro e b _
    change ((-Complex.I) • adjointSlice (variationSlice (X.columnBar e u) (F e))) b =
      variationSlice (X.columnQ e u) (adjointSlice (F e)) b
    rw [X.swap_Q]
  apply (h.left.reverse.scale (-Complex.I)).congr
  intro e b _
  change ((-Complex.I) • adjointSlice (variationSlice (X.columnQ e u) (F e))) b =
    variationSlice (X.columnBar e u) (adjointSlice (F e)) b
  rw [X.swap_bar]

theorem SpinFrame.weight.reverse {T : SpinFrame X u v} (h : T.weight j F G) :
    T.weight j (reverseScales F) (reverseScales G) :=
  fun e E => SliceTurn.real_boost (h e E)

#print axioms XuGap.InnerSlices.reverse
#print axioms XuGap.SpinFrame.weight.reverse

end XuGap
