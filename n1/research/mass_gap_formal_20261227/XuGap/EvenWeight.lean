import XuGap.OddWeight

/-!
# A single pair of odd variations for all choices of units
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

def ContinuumSector.innerQ (X : ContinuumSector S L ι) (u : WeylPair)
    (D : GapScale → ℝ → H →L[ℂ] H) (e : GapScale) :=
  variationSlice (X.columnQ e u) (D e)

def ContinuumSector.innerBar (X : ContinuumSector S L ι) (u : WeylPair)
    (D : GapScale → ℝ → H →L[ℂ] H) (e : GapScale) :=
  variationSlice (X.columnBar e u) (D e)

def EvenWeight (X : ContinuumSector S L ι) (j : ℝ) (u : WeylPair)
    (D : GapScale → ℝ → H →L[ℂ] H) : Prop :=
  ∃ r Y F, OddWeight X (j+1/2) r (X.innerQ u D) Y ∧
    OddWeight X (j+1/2) r (X.innerBar u D) F

theorem EvenWeight.family (d : EvenWeight X j u D) (T : CapLift X.action)
    (hu : spinRay u 0 = 1) :
    ∃ K, ∀ e : GapScale, Nonempty (EvenShellFamily (fun E => S.interior (E*e))
      (X.fields.vacuum : H) j K (spinRay u) (sliceTranslate S e (D e))) := by
  obtain ⟨r,Y,F,hq,hb⟩ := d
  obtain ⟨m,C,_,h⟩ := hq.localize.promote hb.localize
  refine ⟨columnOdd C m (r+columnBump.rOut),fun e => ?_⟩
  obtain ⟨⟨a⟩,⟨b⟩⟩ := h e
  exact X.even_family T hu (Classical.choice (hq.reading a)) (Classical.choice (hb.reading b))

#print axioms XuGap.EvenWeight.family

end XuGap
