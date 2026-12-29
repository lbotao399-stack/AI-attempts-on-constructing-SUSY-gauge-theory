import D4Bridge.TimeComparisons

/-! Finite exact test of the truncated sum, with a separate bound on the number of positions and the number of radii. -/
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

def finiteRows (P : PointParity R) (A : TensorWindow B₀ m) (P₀ : Separated I V)
    (T : PolynomialRows V d m) (W : Submodule ℂ (MomentRow V d m)) [FiniteDimensional ℂ W]
    (start : ℝ) : Prop :=
  ∀ p ∈ rowSamples P A P₀ W, ∀ t ∈ timeSamples T.c start,
    rowComparison P A P₀ p (totalRow T t) = 0

theorem finite_rows_iff {W : Submodule ℂ (MomentRow V d m)} [FiniteDimensional ℂ W]
    (hw : ∀ j, T.coeff j ∈ W) (P₀ : Separated I V) (start : ℝ) :
    EuclideanRows P A T ↔ finiteRows P A P₀ T W start := by
  refine ⟨fun cov p _ t _ => ?_,fun h => ?_⟩
  · have e := comparison_row (T := T) (A := A) (P₀ := P₀) p (comparisons_of_rows cov P₀ p)
    simp only [totalRow,map_sum,map_smul,e,smul_zero,Finset.sum_const_zero]
  exact rows_of_comparisons (P₀ := P₀) fun j =>
    sensors_detect (L := rowComparison P A P₀) (hw j)
      (fun p hp => time_comparison start p (h p hp) j)

theorem finite_rows_budget (T : PolynomialRows V d m) (P : PointParity R)
    (A : TensorWindow B₀ m) (P₀ : Separated I V) (start : ℝ) :
    ∃ S : Finset (TurnProbe P B₀ m I), S.card ≤ T.n ∧
      ∃ U : Finset (Set.Ici start), U.card ≤ T.n ∧
      (EuclideanRows P A T ↔ ∀ p ∈ S, ∀ t ∈ U, rowComparison P A P₀ p (totalRow T t) = 0) := by
  obtain ⟨W,hW,le,hw⟩ := row_space T
  exact ⟨rowSamples P A P₀ W,(row_sample_count P A P₀ W).trans le,
    timeSamples T.c start,time_count T.c start,finite_rows_iff hw P₀ start⟩

#print axioms XuGap.NativeSchwartz.finiteRows
#print axioms XuGap.NativeSchwartz.finite_rows_iff
#print axioms XuGap.NativeSchwartz.finite_rows_budget
end XuGap.NativeSchwartz
