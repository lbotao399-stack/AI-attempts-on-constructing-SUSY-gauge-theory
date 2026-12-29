import AnnularFit
import D4Bridge.PartnerEstimate
import D4Bridge.PartnerSites
import XuGap.ActualFaithfulScalarAnchors

/-!
# Partner flux from one finite approximation per shape and central field
-/
noncomputable section
open Filter Topology Set
open scoped Classical
namespace XuGap.AnnularTransfer
open NativeSchwartz

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 250000

variable {I V : Type} [AddCommGroup V] [Module ℂ V]

def Fixed (P₀ : Separated I V) (A₀ : SiteData I V) (s : ℕ → ℝ) : Prop :=
  ∀ (O : V) (h : AnnularShape) (v : V), Coefficients P₀ s (annularMeasurement A₀ s O h v)

theorem partner (P₀ : Separated I V) (A₀ : SiteData I V) {s : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 0)) (coeffs : Fixed P₀ A₀ s) (y : V) (R : RotationFields V) :
    partnerFlux R annularCartan (annularMeasurement A₀ s y)
      (weightPair (fun n => (s n : ℂ)) (annularMeasurement A₀ s y)) ∈
      fluxSeries P₀ 1 := by
  have hc : Tendsto (fun n => (s n : ℂ)) atTop (𝓝 0) := by
    simpa using Complex.continuous_ofReal.continuousAt.tendsto.comp hs
  exact partner_estimate R annularCartan P₀ hc
    (fun h v => flux (from_coefficients (coeffs y h v)) hs)

variable {H ι Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group Λ] [TopologicalSpace Λ]
  {J : JointSpectrum H} (Z : ContinuumSector J Λ ι)

def PartnerStatement {U τ : Type} [AddCommGroup U] [Module ℂ U]
    (F : PointMultiplet Z.fields.susy U τ) : Prop :=
  ∀ {I : Type} (P₀ : Separated I U) (A₀ : SiteData I U) {s : ℕ → ℝ},
    Tendsto s atTop (𝓝 0) → Fixed P₀ A₀ s → partnerFit (Z := Z) F P₀ A₀ s

theorem for_point {U τ : Type} [AddCommGroup U] [Module ℂ U]
    (F : PointMultiplet Z.fields.susy U τ) : PartnerStatement Z F := by
  intro I P₀ A₀ s hs coeffs y _
  exact partner P₀ A₀ hs coeffs y F.fields

theorem for_faithful (K : ActualOperators8Labels Z.fields)
    (A : ActualFreeFZAnchors Z.fields) :
    PartnerStatement Z (actualFaithfulPointMultiplet Z.fields K A) :=
  for_point Z (actualFaithfulPointMultiplet Z.fields K A)

#print axioms XuGap.AnnularTransfer.Fixed
#print axioms XuGap.AnnularTransfer.partner
#print axioms XuGap.AnnularTransfer.PartnerStatement
#print axioms XuGap.AnnularTransfer.for_point
#print axioms XuGap.AnnularTransfer.for_faithful
end XuGap.AnnularTransfer
