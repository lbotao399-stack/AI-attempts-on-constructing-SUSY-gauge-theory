import AnnularSeed
import AnnularPartner

/-!
# The degree zero seed suffices for the partner estimate
-/
noncomputable section
open Filter Topology Set
open scoped Classical
namespace XuGap.AnnularTransfer
open NativeSchwartz

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 250000

variable {I V : Type} [AddCommGroup V] [Module ℂ V]
    {P₀ : Separated I V} {A₀ : SiteData I V} {s : ℕ → ℝ}

theorem fixed_of_seeds (a : SeedBound P₀ A₀ s) : Fixed P₀ A₀ s := by
  intro O h v
  simpa only [zpow_zero,one_mul] using a 0 h v O

variable {H ι Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group Λ] [TopologicalSpace Λ]
  {J : JointSpectrum H} (Z : ContinuumSector J Λ ι)

def SeedPartner {U τ : Type} [AddCommGroup U] [Module ℂ U]
    (F : PointMultiplet Z.fields.susy U τ) : Prop :=
  ∀ {I : Type} (P₀ : Separated I U) (A₀ : SiteData I U) {s : ℕ → ℝ},
    Tendsto s atTop (𝓝 0) → SeedBound P₀ A₀ s → partnerFit (Z := Z) F P₀ A₀ s

theorem faithful_seed (K : ActualOperators8Labels Z.fields)
    (A : ActualFreeFZAnchors Z.fields) :
    SeedPartner Z (actualFaithfulPointMultiplet Z.fields K A) := by
  intro I P₀ A₀ s hs a
  exact for_faithful Z K A P₀ A₀ hs (fixed_of_seeds a)

#print axioms XuGap.AnnularTransfer.fixed_of_seeds
#print axioms XuGap.AnnularTransfer.SeedPartner
#print axioms XuGap.AnnularTransfer.faithful_seed
end XuGap.AnnularTransfer
