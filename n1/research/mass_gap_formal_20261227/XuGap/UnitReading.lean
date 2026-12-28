import XuGap.UnitTurn
import XuGap.InnerApprox

/-!
# Physical shell frames from fixed-unit matrix elements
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

variable {T : SpinFrame X u v} (h : T.unitTurn j D Y)
    (hd : CoherentSlice S physicalUnit D) (hy : CoherentSlice S physicalUnit Y)

include h hd hy in
def SpinFrame.unitTurn.reading (a : SliceApprox X physicalUnit r true Y)
    (g : SliceGrowth Y m C) :
    OddReading X physicalUnit j C (r+columnBump.rOut) m D where
  form := S.finiteRead physicalUnit D
  entry := hd.entry
  reference := S.finiteRead physicalUnit Y
  rotated := Y
  read := hy.entry
  growth := g
  localized := a.localized g columnBump le_rfl
  boost := fun E he hu => ⟨T.boost ⟨E,he,hu⟩,SliceTurn.boost (h _)⟩

variable (A : CapLift X.action)

include h hd hy A in
theorem SpinFrame.unitTurn.odd_family (a : SliceApprox X physicalUnit r true Y) :
    ∃ K, Nonempty (OddShellFamily S.interior (X.fields.vacuum : H) j K
      (sliceTranslate S physicalUnit D)) := by
  obtain ⟨m,C,g⟩ := a.growth
  refine ⟨columnOdd C m (r+columnBump.rOut),?_⟩
  have w := (h.reading hd hy a g).realize A
  simpa only [show (physicalUnit : ℝ) = 1 from rfl,mul_one] using w

include h hd hy A in
theorem SpinFrame.unitTurn.even_family (a : InnerLimit X r v Y) :
    ∃ K, Nonempty (EvenShellFamily S.interior (X.fields.vacuum : H) j K
      (spinRay u) (sliceTranslate S physicalUnit D)) := by
  obtain ⟨m,C,g⟩ := a.1.growth
  obtain ⟨n,B,k⟩ := a.2.growth
  have w := h.left.reading ((X.reference_pair u).1.variation hd)
    ((X.reference_pair v).1.variation hy) a.1 (g.enlarge (le_max_left m n) (le_max_left C B))
  have z := h.right.reading ((X.reference_pair u).2.variation hd)
    ((X.reference_pair v).2.variation hy) a.2 (k.enlarge (le_max_right m n) (le_max_right C B))
  refine ⟨columnOdd (max C B) (max m n) (r+columnBump.rOut),?_⟩
  have t := ContinuumSector.even_family A T.lab w z
  simpa only [show (physicalUnit : ℝ) = 1 from rfl,mul_one] using t

#print axioms XuGap.SpinFrame.unitTurn.odd_family
#print axioms XuGap.SpinFrame.unitTurn.even_family

end XuGap
