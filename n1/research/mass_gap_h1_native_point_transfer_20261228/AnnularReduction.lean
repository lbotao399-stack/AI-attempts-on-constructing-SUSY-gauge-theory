import D4Bridge.AnnularTransport
import D4Bridge.AnnularSpin
import D4Bridge.AnnularInputs

/-! The rotation identity is deduced on the original multiplet from the unprojected separated measurements. There is no choice of new probes. -/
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

theorem tensor_ward_of_sites (T₀ : SeparatedTests P P₀ A₀) {s : ℕ → ℝ}
    (pos : ∀ n, 0 < s n) (hs : Tendsto s atTop (𝓝 0))
    (fit : fixedAnnularFit F P₀ A₀ s) (stress : leftAnnularLaw F K P₀ A₀ s) :
    TensorWard F K := by
  have nz (n : ℕ) : (s n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pos n).ne'
  have lim : Tendsto (fun n => (s n : ℂ)) atTop (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).comp hs
  apply tensor_ward_of_annuli (K := K) (P := P) T₀ annularCartan nz lim
    (annularMeasurement A₀ s) _ _ _ stress
  · exact fit
  · intro y hy
    exact annular_transport (T₀.dotted 1) pos hs hy
  · intro y _ i
    exact ⟨annular_spin F T₀.position pos hs y i 0,annular_spin F T₀.position pos hs y i 1⟩

#print axioms XuGap.NativeSchwartz.tensor_ward_of_sites
end XuGap.NativeSchwartz
