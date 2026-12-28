import XuGap.SliceTurn
import XuGap.UniformAlgebra

/-!
# Obtaining a common odd family from a finite-band tensor law

The rotated field is held fixed as the external shell energy varies.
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

structure OddWeight (X : ContinuumSector S L ι) (j r : ℝ)
    (D Y : GapScale → ℝ → H →L[ℂ] H) : Prop where
  compatible : ∀ e, CoherentSlice S e (D e)
  localize : UniformSlice X r true Y
  turn : ∀ e E, 0 < E → E ≤ 1 → ∃ B : AdaptedBoost X.action E,
    SliceTurn X.action B.g e (boostFactor E j) (D e) (Y e)

theorem UniformSlice.coherent {p : Bool} (d : UniformSlice X r p D) (e : GapScale) :
    CoherentSlice S e (D e) := by
  obtain ⟨_,_,h⟩ := d
  exact (Classical.choice (h e)).compatible

theorem OddWeight.reading (d : OddWeight X j r D Y) {K : ℝ} {e : GapScale}
    (h : RegularSlice X e r true (Y e) m K) :
    Nonempty (OddReading X e j K (r+columnBump.rOut) m (D e)) := by
  refine ⟨h.approx.reading h.growth le_rfl (CoherentSlice.entry (d.compatible e)) (CoherentSlice.entry h.compatible) ?_⟩
  intro E he ht
  obtain ⟨B,hB⟩ := d.turn e E he ht
  exact ⟨B,SliceTurn.boost hB⟩

theorem OddWeight.odd_family (d : OddWeight X j r D Y) (T : CapLift X.action) :
    ∃ K, ∀ e : GapScale, Nonempty (OddShellFamily (fun E => S.interior (E*e))
      (X.fields.vacuum : H) j K (sliceTranslate S e (D e))) := by
  obtain ⟨m,C,h⟩ := d.localize
  refine ⟨columnOdd C m (r+columnBump.rOut),fun e => ?_⟩
  obtain ⟨a⟩ := d.reading (Classical.choice (h e))
  exact a.realize T

#print axioms XuGap.UniformSlice.coherent
#print axioms XuGap.OddWeight.reading
#print axioms XuGap.OddWeight.odd_family

end XuGap
