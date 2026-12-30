import XuGap.InnerSlices
import XuGap.KernelVariation
import XuGap.SliceApproxLimit

/-!
# Local approximation of the two physical variations at unit separation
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

def InnerApprox (X : ContinuumSector S L ι) (r : ℝ) (u : WeylPair) (D : ℝ → H →L[ℂ] H) :=
  Nonempty (FieldApprox X physicalUnit r true (variationSlice (X.columnQ physicalUnit u) D)) ∧
  Nonempty (FieldApprox X physicalUnit r true (variationSlice (X.columnBar physicalUnit u) D))

def InnerLimit (X : ContinuumSector S L ι) (r : ℝ) (u : WeylPair) (D : ℝ → H →L[ℂ] H) :=
  SliceApprox X physicalUnit r true (variationSlice (X.columnQ physicalUnit u) D) ∧
  SliceApprox X physicalUnit r true (variationSlice (X.columnBar physicalUnit u) D)

theorem InnerApprox.limit (a : InnerApprox X r u D) : InnerLimit X r u D :=
  ⟨(Classical.choice a.1).outer,(Classical.choice a.2).outer⟩

theorem InnerApprox.fixed {D : GapScale → ℝ → H →L[ℂ] H} (a : InnerSlices X r u D) :
    InnerApprox X r u (D physicalUnit) := by
  obtain ⟨_,_,k⟩ := a.left
  obtain ⟨_,_,l⟩ := a.right
  exact ⟨⟨(Classical.choice (k physicalUnit)).approx⟩,
    ⟨(Classical.choice (l physicalUnit)).approx⟩⟩

theorem InnerLimit.add (a : InnerLimit X r u D) (b : InnerLimit X r u Y) :
    InnerLimit X r u (D+Y) := by
  refine ⟨(a.1.add b.1).congr ?_,(a.2.add b.2).congr ?_⟩ <;>
    intros <;> simp only [variationSlice,Pi.add_apply,map_add]

theorem WilsonWord.local_inner (A : WilsonWord (H →L[ℂ] H)) (P : FinitePart)
    (hu : spinRay u 0 = 1)
    (h : ∀ t, 0 ≤ t → InnerApprox X r u (S.restore m (A.field t))) :
    InnerLimit X r u (S.restore m (A.integrated P)) :=
  ⟨A.local_variation P (fun _ he => (X.column_bound physicalUnit u he hu).1)
      (fun t ht => (h t ht).1),
    A.local_variation P (fun _ he => (X.column_bound physicalUnit u he hu).2)
      (fun t ht => (h t ht).2)⟩

end XuGap
