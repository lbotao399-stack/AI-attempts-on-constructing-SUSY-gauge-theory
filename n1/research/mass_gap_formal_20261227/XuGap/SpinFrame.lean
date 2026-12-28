import XuGap.InnerSlices

/-!
# A common frame for all factors and both physical variations

The reference polarization and the rotated fields are independent
of the boost energy. Their high energy costs can then be fixed.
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

structure SpinFrame (X : ContinuumSector S L ι) (u v : WeylPair) where
  lab : spinRay u 0 = 1
  axes : spinRay v 0 = 1
  boost : ∀ E : GapScale, AdaptedBoost X.action E
  spin : ∀ E : GapScale, SpinTurn X (boost E).g E u v

variable {v : WeylPair} (T : SpinFrame X u v)

def SpinFrame.weight (j : ℝ) (D Y : GapScale → ℝ → H →L[ℂ] H) : Prop :=
  ∀ e E : GapScale, SliceTurn X.action (T.boost E).g e (boostFactor E j) (D e) (Y e)

theorem SpinFrame.even (a : InnerSlices X r u D) (b : InnerSlices X R v Y)
    (h : T.weight j D Y) : EvenWeight X j u D := by
  refine ⟨R,X.innerQ v Y,X.innerBar v Y,
    ⟨a.left.coherent,b.left,?_⟩,⟨a.right.coherent,b.right,?_⟩⟩
  · intro e E he hu
    let d : GapScale := ⟨E,he,hu⟩
    exact ⟨T.boost d,(T.spin d).inner_left (h e d)⟩
  intro e E he hu
  let d : GapScale := ⟨E,he,hu⟩
  exact ⟨T.boost d,(T.spin d).inner_right (h e d)⟩

theorem SpinFrame.odd (a : UniformSlice X r true D) (b : UniformSlice X R true Y)
    (h : T.weight j D Y) : OddWeight X j R D Y := by
  refine ⟨a.coherent,b,?_⟩
  intro e E he hu
  let d : GapScale := ⟨E,he,hu⟩
  exact ⟨T.boost d,h e d⟩

#print axioms XuGap.SpinFrame.even
#print axioms XuGap.SpinFrame.odd

end XuGap
