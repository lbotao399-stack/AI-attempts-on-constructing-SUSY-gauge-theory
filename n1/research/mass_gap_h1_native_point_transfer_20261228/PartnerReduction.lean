import D4Bridge.PartnerEstimate
import D4Bridge.PartnerSites

/-! Pass from the explicit odd insertion to exactness of the left Cartan action. -/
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

omit [MeasurableSpace Λ] in
theorem annular_fit_partner {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0))
    (fit : fixedAnnularFit F P₀ A₀ s) : partnerFit F P₀ A₀ s := by
  intro y hy
  have lim : Tendsto (fun n => (s n : ℂ)) atTop (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).comp hs
  exact partner_estimate (L := annularMeasurement A₀ s y) F.fields annularCartan P₀ lim
    (fit y hy)

theorem tensor_ward_of_partner (T₀ : SeparatedTests P P₀ A₀) {s : ℕ → ℝ}
    (pos : ∀ n, 0 < s n) (hs : Tendsto s atTop (𝓝 0))
    (fit : partnerFit F P₀ A₀ s) (stress : leftAnnularLaw F K P₀ A₀ s) :
    TensorWard F K := by
  intro y hy
  rw [hook_column_one] at hy
  rw [hook_column_one]
  have nz (n : ℕ) : (s n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pos n).ne'
  obtain ⟨c,hc,e⟩ := stress y hy
  exact partner_exact (L := annularMeasurement A₀ s y) (move := (T₀.dotted 1).move)
    F.fields annularCartan P₀ nz (T₀.dotted 1).one (annular_transport (T₀.dotted 1) pos hs hy)
    (fun j => annular_spin F T₀.position pos hs y j 0)
    (fun j => annular_spin F T₀.position pos hs y j 1) (fit y hy) hc e

#print axioms XuGap.NativeSchwartz.annular_fit_partner
#print axioms XuGap.NativeSchwartz.tensor_ward_of_partner
end XuGap.NativeSchwartz
