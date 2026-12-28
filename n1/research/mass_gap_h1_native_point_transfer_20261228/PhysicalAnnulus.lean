import D4Bridge.PhysicalRotationFlux
import D4Bridge.PartnerReduction

/-! Stress normalization for the fixed annulus. The normalization parameter is the same nonzero real number used for the ordinary charge. -/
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

set_option synthInstance.maxHeartbeats 180000

def physicalAnnularLaw (F : PointMultiplet Z.fields.susy V τ) (κ : ℝ) (K : TensorBasis V)
    (P₀ : Separated I V) (A₀ : SiteData I V) (s : ℕ → ℝ) : Prop :=
  ∀ y, F.bar 1 y = 0 → ∃ c : ℂ, c ≠ 0 ∧ ∀ i,
    Tendsto (fun n => spinStressFlux annularCartan (annularMeasurement A₀ s y) (fzStress F κ) n i)
      atTop (𝓝 (c * P₀.eval i (K.axis diagonalRate y)))

theorem physical_annular_iff {κ : ℝ} (hk : κ ≠ 0) {s : ℕ → ℝ} :
    physicalAnnularLaw F κ K P₀ A₀ s ↔ leftAnnularLaw F K P₀ A₀ s := by
  have a : Complex.I*κ ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hk)
  have e (y : V) (i : I) (n : ℕ) :
      F.fields.flux annularCartan (annularMeasurement A₀ s y) n i =
        (Complex.I*κ) * spinStressFlux annularCartan (annularMeasurement A₀ s y)
          (fzStress F κ) n i := by
    rw [← physical_flux F annularCartan (annularMeasurement A₀ s y) hk]
    rfl
  constructor
  · intro h y hy
    obtain ⟨c,hc,t⟩ := h y hy
    refine ⟨(Complex.I*κ)*c,mul_ne_zero a hc,fun i => ?_⟩
    simp_rw [e y i]
    rw [mul_assoc (Complex.I * (κ:ℂ)) c]
    exact (t i).const_mul _
  · intro h y hy
    obtain ⟨c,hc,t⟩ := h y hy
    refine ⟨(Complex.I*κ)⁻¹*c,mul_ne_zero (inv_ne_zero a) hc,fun i => ?_⟩
    have lim := (t i).const_mul (Complex.I*κ)⁻¹
    simp_rw [e y i,inv_mul_cancel_left₀ a] at lim
    rw [mul_assoc]
    exact lim

#print axioms XuGap.NativeSchwartz.physicalAnnularLaw
#print axioms XuGap.NativeSchwartz.physical_annular_iff
end XuGap.NativeSchwartz
