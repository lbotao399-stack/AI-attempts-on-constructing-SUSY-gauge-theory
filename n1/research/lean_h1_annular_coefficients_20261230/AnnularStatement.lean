import D4Bridge.PartnerSites
import XuGap.NativeOriginalB7PhysicalAnnulus947
import XuGap.ActualFaithfulScalarAnchors

/-!
# The two original annular implications, with no local proof imports
-/
noncomputable section
open Filter Topology Set
open scoped Classical
namespace XuGap.AnnularTransfer
open NativeSchwartz

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 250000

open NativeOriginalB7PhysicalAnnulus947

variable {H ι Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group Λ] [TopologicalSpace Λ]
  {J : JointSpectrum H} (Z : ContinuumSector J Λ ι)

def TwoFits {V τ : Type} [AddCommGroup V] [Module ℂ V]
    (F : PointMultiplet Z.fields.susy V τ) : Prop :=
  ∀ {I : Type} (P₀ : Separated I V) (A₀ : SiteData I V) {s : ℕ → ℝ},
    Tendsto s atTop (𝓝 0) →
    ((∀ (y : V) (h : AnnularShape) (v : V),
      ∃ (N : ℕ) (label : Fin N → V) (c : ℕ → Fin N → ℂ),
      ∀ i : I, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
        ‖annularMeasurement A₀ s y h v n i -
          P₀.eval i (∑ j, c n j • label j)‖ ≤ B * s n) →
      partnerFit (Z := Z) F P₀ A₀ s) ∧
    ((∀ (k : ℤ) (h : AnnularShape) (v O : V),
      ∃ (N : ℕ) (label : Fin N → V) (c : ℕ → Fin N → ℂ),
      ∀ i : I, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
        ‖(s n : ℂ)^k * annularMeasurement A₀ s O h v n i -
          P₀.eval i (∑ j, c n j • label j)‖ ≤ B * s n) →
      ∀ (h : familySpace (E := AnnularShape) (fun n => (s n : ℂ))) (v O : V),
      ∃ (E : Submodule ℂ V) (_ : FiniteDimensional ℂ E) (Y : ℕ → E),
      ∀ i, Tendsto (fun n => annularMeasurement A₀ s O (h.val n) v n i -
        P₀.eval i (Y n)) atTop (𝓝 0))

def Target : Prop :=
  ∀ {H ι Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group Λ] [TopologicalSpace Λ]
    {J : JointSpectrum H} (Z : ContinuumSector J Λ ι)
    (K : ActualOperators8Labels Z.fields) (A : ActualFreeFZAnchors Z.fields),
    TwoFits Z (actualFaithfulPointMultiplet Z.fields K A)

#print axioms XuGap.AnnularTransfer.TwoFits
#print axioms XuGap.AnnularTransfer.Target
end XuGap.AnnularTransfer
