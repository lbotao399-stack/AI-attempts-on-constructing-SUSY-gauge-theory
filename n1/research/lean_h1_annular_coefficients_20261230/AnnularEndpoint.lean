import AnnularOriginal
import AnnularStatement

/-!
# Both original annular interfaces for one faithful multiplet
-/
noncomputable section
open Filter Topology Set
open scoped Classical
namespace XuGap.AnnularTransfer
open NativeSchwartz

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 250000

variable {H ι Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group Λ] [TopologicalSpace Λ]
  {J : JointSpectrum H} (Z : ContinuumSector J Λ ι)

theorem at_point {V τ : Type} [AddCommGroup V] [Module ℂ V]
    (F : PointMultiplet Z.fields.susy V τ) : TwoFits Z F := by
  intro I P₀ A₀ s hs
  constructor
  · exact for_point Z F P₀ A₀ hs
  · intro b
    exact family_fit (P₀ := P₀) (A₀ := A₀) (s := s) b hs

theorem verified : Target := by
  intro H ι Λ _ _ _ _ _ J Z K A
  exact at_point Z (actualFaithfulPointMultiplet Z.fields K A)

#print axioms XuGap.AnnularTransfer.at_point
#print axioms XuGap.AnnularTransfer.verified
end XuGap.AnnularTransfer
