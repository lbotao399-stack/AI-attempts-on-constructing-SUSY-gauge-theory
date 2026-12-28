import D4Bridge.PartnerTest
import D4Bridge.AnnularReduction

/-! Take just one predetermined combination of two-insertion measurements per closed central field. Its charge transport uses the original spectator map. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}


variable {I T : Type} [AddCommGroup T] [Module ℂ T] {P₀ : Separated I V}
    {A₀ : SiteData I V} {K : TensorBasis V}
variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R}

set_option synthInstance.maxHeartbeats 180000

def measuredPartner (F : PointMultiplet Z.fields.susy V τ) (A₀ : SiteData I V)
    (s : ℕ → ℝ) (y : V) : ℕ → I → ℂ :=
  partnerFlux F.fields annularCartan (annularMeasurement A₀ s y)
    (weightPair (fun n => (s n : ℂ)) (annularMeasurement A₀ s y))

def partnerFit (F : PointMultiplet Z.fields.susy V τ) (P₀ : Separated I V)
    (A₀ : SiteData I V) (s : ℕ → ℝ) : Prop :=
  ∀ y, F.bar 1 y = 0 → measuredPartner F A₀ s y ∈ fluxSeries P₀ 1

theorem measured_partner_flux (T₀ : SeparatedTests P P₀ A₀) {s : ℕ → ℝ}
    (pos : ∀ n, 0 < s n) (hs : Tendsto s atTop (𝓝 0)) {y : V} (hy : F.bar 1 y = 0)
    (i : I) : ∀ᶠ n in atTop, F.fields.flux annularCartan (annularMeasurement A₀ s y) n i =
      measuredPartner F A₀ s y n ((T₀.dotted 1).move i) := by
  have nz (n : ℕ) : (s n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pos n).ne'
  exact partner_test (L := annularMeasurement A₀ s y) (move := (T₀.dotted 1).move)
    F.fields annularCartan nz (annular_transport (T₀.dotted 1) pos hs hy)
    (fun j => annular_spin F T₀.position pos hs y j 0)
    (fun j => annular_spin F T₀.position pos hs y j 1) i

#print axioms XuGap.NativeSchwartz.measuredPartner
#print axioms XuGap.NativeSchwartz.partnerFit
#print axioms XuGap.NativeSchwartz.measured_partner_flux
end XuGap.NativeSchwartz
