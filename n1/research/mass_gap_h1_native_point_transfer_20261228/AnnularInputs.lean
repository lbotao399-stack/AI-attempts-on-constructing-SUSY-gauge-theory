import D4Bridge.AnnularMeasurement

/-! A fixed-shape approximation and the normalization of one component of the rotational stress flux. The approximating fields are shared across the separated spectators. -/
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

def fixedAnnularFit (F : PointMultiplet Z.fields.susy V τ) (P₀ : Separated I V)
    (A₀ : SiteData I V) (s : ℕ → ℝ) : Prop :=
  ∀ y, F.bar 1 y = 0 → ∀ (h : AnnularShape) x,
    ∃ E : Submodule ℂ V, FiniteDimensional ℂ E ∧ ∃ Y : ℕ → V,
      (∀ n, Y n ∈ E) ∧ ∀ i, Tendsto
        (fun n => annularMeasurement A₀ s y h x n i - P₀.eval i (Y n)) atTop (𝓝 0)

def leftAnnularLaw (F : PointMultiplet Z.fields.susy V τ) (K : TensorBasis V)
    (P₀ : Separated I V) (A₀ : SiteData I V) (s : ℕ → ℝ) : Prop :=
  ∀ y, F.bar 1 y = 0 → ∃ c : ℂ, c ≠ 0 ∧ ∀ i,
    Tendsto (fun n => F.fields.flux annularCartan (annularMeasurement A₀ s y) n i)
      atTop (𝓝 (c * P₀.eval i (K.axis diagonalRate y)))

#print axioms XuGap.NativeSchwartz.fixedAnnularFit
#print axioms XuGap.NativeSchwartz.leftAnnularLaw
end XuGap.NativeSchwartz
