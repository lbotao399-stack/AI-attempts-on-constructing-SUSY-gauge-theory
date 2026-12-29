import AnnularConclusion

/-!
# Typed endpoints for the faithful original current multiplet
-/
noncomputable section
open Filter Topology Set
open scoped Classical
namespace XuGap.AnnularTransfer
open NativeSchwartz

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 250000

def Original : Prop :=
  ∀ {H ι Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group Λ] [TopologicalSpace Λ]
    {J : JointSpectrum H} (Z : ContinuumSector J Λ ι)
    (K : ActualOperators8Labels Z.fields) (A : ActualFreeFZAnchors Z.fields),
    PartnerStatement Z (actualFaithfulPointMultiplet Z.fields K A) ∧
    Conclusion Z (actualFaithfulPointMultiplet Z.fields K A)

theorem original : Original := by
  intro H ι Λ _ _ _ _ _ J Z K A
  exact ⟨for_faithful Z K A, actual Z K A⟩

#print axioms XuGap.AnnularTransfer.Original
#print axioms XuGap.AnnularTransfer.original
end XuGap.AnnularTransfer
