import D4Bridge.FluxExact

/-! Use the dotted charge on the same separated probes. Only its transport past a closed central insertion is needed. -/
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

omit [MeasurableSpace Λ] in
theorem hook_column_one (F : PointMultiplet Z.fields.susy V τ) :
    F.rightHook.q (spinUnit 1) = F.bar 1 :=
  spinColumn_unit F.bar 1

theorem tensor_ward_of_annuli (T₀ : SeparatedTests P P₀ A₀) {r : ℕ → ℂ}
    (D : RotationTests T) (nz : ∀ n, r n ≠ 0) (hr : Tendsto r atTop (𝓝 0))
    (L : V → AnnularPair T V I)
    (fit : ∀ y, F.bar 1 y = 0 → ∀ h x, L y h x ∈ fluxSeries P₀ 1)
    (ward : ∀ y, F.bar 1 y = 0 → ∀ h x i, ∀ᶠ n in atTop,
        L y h (F.bar 1 x) n i = L y h x n ((T₀.dotted 1).move i))
    (parts : ∀ y, F.bar 1 y = 0 → ∀ i, scaledParts r (L y) (F.deriv i 0) (D.p i) ∧
      scaledParts r (L y) (F.deriv i 1) (D.d i))
    (stress : ∀ y, F.bar 1 y = 0 → ∃ c : ℂ, c ≠ 0 ∧ ∀ i,
      Tendsto (fun n => F.fields.flux D (L y) n i) atTop
        (𝓝 (c * P₀.eval i (K.axis diagonalRate y)))) :
    TensorWard F K := by
  intro y hy
  rw [hook_column_one] at hy
  rw [hook_column_one]
  obtain ⟨c,hc,e⟩ := stress y hy
  exact flux_exact P₀ F.fields D nz hr (T₀.dotted 1).one (fit y hy)
    (ward y hy) (fun i => (parts y hy i).1) (fun i => (parts y hy i).2) hc e

#print axioms XuGap.NativeSchwartz.hook_column_one
#print axioms XuGap.NativeSchwartz.tensor_ward_of_annuli
end XuGap.NativeSchwartz
