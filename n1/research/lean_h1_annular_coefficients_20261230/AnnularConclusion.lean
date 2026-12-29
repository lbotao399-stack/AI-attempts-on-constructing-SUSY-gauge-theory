import AnnularSparse
import AnnularSuperpose
import AnnularSeedPartner

/-!
# Simultaneous finite fits for all Laurent families and the original partner law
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

def Conclusion {V τ : Type} [AddCommGroup V] [Module ℂ V]
    (F : PointMultiplet Z.fields.susy V τ) : Prop :=
  ∀ {I : Type} (P₀ : Separated I V) (A₀ : SiteData I V) {s : ℕ → ℝ},
    Tendsto s atTop (𝓝 0) → (∀ n, 0 < s n) → Sparse P₀ A₀ s →
      FamilyBound P₀ A₀ s ∧ partnerFit (Z := Z) F P₀ A₀ s ∧
      ∀ (h : Family s) (v O : V),
        ∃ (E : Submodule ℂ V) (_ : FiniteDimensional ℂ E) (Y : ℕ → E),
        ∀ i, Tendsto (fun n => annularMeasurement A₀ s O (h.val n) v n i -
          P₀.eval i (Y n)) atTop (𝓝 0)

theorem conclude {V τ : Type} [AddCommGroup V] [Module ℂ V]
    (F : PointMultiplet Z.fields.susy V τ) : Conclusion Z F := by
  intro I P₀ A₀ s hs pos a
  have b := (sparse_iff P₀ A₀ s hs pos).mp a
  exact ⟨(seed_iff P₀ A₀ s).mp b, for_point Z F P₀ A₀ hs (fixed_of_seeds b), family_fit b hs⟩

theorem actual (K : ActualOperators8Labels Z.fields) (A : ActualFreeFZAnchors Z.fields) :
    Conclusion Z (actualFaithfulPointMultiplet Z.fields K A) :=
  conclude Z (actualFaithfulPointMultiplet Z.fields K A)

#print axioms XuGap.AnnularTransfer.Conclusion
#print axioms XuGap.AnnularTransfer.conclude
#print axioms XuGap.AnnularTransfer.actual
end XuGap.AnnularTransfer
