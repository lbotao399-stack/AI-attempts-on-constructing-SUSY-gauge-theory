import D4Bridge.RowSeparation

/-! Evaluate covariance on a finite family fixed by the allowed subspace of coefficient rows. Its construction uses neither the radial germs nor their values. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped InnerProductSpace ComplexConjugate ENNReal Classical


variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {B₀ : TensorBasis V} {R : PointLorentz C B}
    {P : PointParity R} {Y : SpecialTensor R}
variable {m d : ℕ} {A : TensorWindow B₀ m}
attribute [local instance] sphere_compact
attribute [local instance] angularHilbert_finite
open scoped TensorProduct
variable {I : Type} {P₀ : Separated I V} {A₀ : SiteData I V}
    {T : PolynomialRows V d m} {s : V}
variable {l : V} {c : FinitePart}

def rowSamples (P : PointParity R) (A : TensorWindow B₀ m) (P₀ : Separated I V)
    (W : Submodule ℂ (MomentRow V d m)) [FiniteDimensional ℂ W] :=
  sensors W (rowComparison P A P₀)

theorem row_sample_count (P : PointParity R) (A : TensorWindow B₀ m) (P₀ : Separated I V)
    (W : Submodule ℂ (MomentRow V d m)) [FiniteDimensional ℂ W] :
    (rowSamples P A P₀ W).card ≤ Module.finrank ℂ W :=
  (finite_sensors W (rowComparison P A P₀)).choose_spec.1

theorem sampled_rows {W : Submodule ℂ (MomentRow V d m)} [FiniteDimensional ℂ W]
    (hw : ∀ j, T.coeff j ∈ W) :
    EuclideanRows P A T ↔ ∀ p ∈ rowSamples P A P₀ W,
      ∀ᶠ t in atTop, rowComparison P A P₀ p (totalRow T t) = 0 := by
  refine ⟨fun cov p _ => comparisons_of_rows cov P₀ p,fun h => ?_⟩
  apply rows_of_comparisons (P₀ := P₀)
  intro j
  exact sensors_detect (L := rowComparison P A P₀) (hw j)
    (fun p hp => comparison_row p (h p hp) j)

theorem row_space (T : PolynomialRows V d m) :
    ∃ W : Submodule ℂ (MomentRow V d m), FiniteDimensional ℂ W ∧
      Module.finrank ℂ W ≤ T.n ∧ ∀ j, T.coeff j ∈ W := by
  refine ⟨Submodule.span ℂ (Set.range T.coeff),
    FiniteDimensional.span_of_finite _ (Set.finite_range _),?_,
    fun _ => Submodule.subset_span (Set.mem_range_self _)⟩
  simpa only [Fintype.card_fin] using (finrank_range_le_card (R := ℂ) T.coeff)

#print axioms XuGap.NativeSchwartz.rowSamples
#print axioms XuGap.NativeSchwartz.row_sample_count
#print axioms XuGap.NativeSchwartz.sampled_rows
#print axioms XuGap.NativeSchwartz.row_space
end XuGap.NativeSchwartz
