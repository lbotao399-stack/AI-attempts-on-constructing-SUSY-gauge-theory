import XuGap.RestoreKernel
import XuGap.PhysicalVariation
import XuGap.WilsonClosure

/-!
# The local condition on kernels before taking the finite part
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

variable {X} {m : ℕ} {r : ℝ} {Q D : ℝ → H →L[ℂ] H}
    {p : Bool} {u : WeylPair}
    (A : WilsonWord (H →L[ℂ] H)) (P : FinitePart)

def ContinuumSector.prelocal (X : ContinuumSector S L ι) (r : ℝ) (p : Bool)
    (Y : ℝ → (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H)) :
    Submodule ℂ (H →L[ℂ] H) where
  carrier := {a | Nonempty (FieldApprox X physicalUnit r p (fun c => Y c a))}
  zero_mem' := by
    change Nonempty (FieldApprox _ _ _ _ _)
    simp only [map_zero]
    exact ⟨FieldApprox.zero X physicalUnit r p⟩
  add_mem' := by
    rintro a b ⟨ha⟩ ⟨hb⟩
    change Nonempty (FieldApprox _ _ _ _ _)
    simp only [map_add]
    exact ⟨ha.add hb⟩
  smul_mem' := by
    rintro z a ⟨ha⟩
    change Nonempty (FieldApprox _ _ _ _ _)
    simp only [map_smul]
    exact ⟨ha.scale z⟩

theorem WilsonWord.slice_approx
    (Y : ℝ → (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H))
    (g : ∀ a, ‖a‖ ≤ ‖A.integrated P‖+1 → SliceGrowth (fun c => Y c a) m r)
    {R : ℝ} (h : ∀ t, 0 ≤ t → Nonempty
      (FieldApprox X physicalUnit R p (fun c => Y c (A.field t)))) :
    SliceApprox X physicalUnit R p (fun c => Y c (A.integrated P)) := by
  obtain ⟨f,hf,hg⟩ := A.bounded_approx P (X.prelocal R p Y) h
  refine ⟨fun n c => Y c (f n),m,r,fun j => ?_,fun n =>
    ⟨g _ (hg n).2,(hg n).1⟩⟩
  exact ((Y _).continuous.tendsto _).comp hf

#print axioms XuGap.WilsonWord.slice_approx

end XuGap
