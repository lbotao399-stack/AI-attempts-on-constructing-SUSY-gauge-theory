import D4Bridge.SampleMeasurements
import D4Bridge.FiniteRows
import D4Bridge.ContinuumCircles

/-! The sampled estimates follow from the continuum pole hypotheses. The whole covariance test can use the coefficient span of the given table. -/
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

attribute [local instance] poleAngles_compact
def coefficientSpace (T : PolynomialRows V d m) : Submodule ℂ (MomentRow V d m) :=
  Submodule.span ℂ (Set.range T.coeff)

theorem coefficient_finite (T : PolynomialRows V d m) :
    FiniteDimensional ℂ (coefficientSpace T) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

def sampledCovariance (P : PointParity R) (A : TensorWindow B₀ m) (P₀ : Separated I V)
    (T : PolynomialRows V d m) (start : ℝ) : Prop :=
  letI := coefficient_finite T
  finiteRows P A P₀ T (coefficientSpace T) start

theorem sampled_covariance_iff (P₀ : Separated I V) (start : ℝ) :
    sampledCovariance P A P₀ T start ↔ EuclideanRows P A T := by
  letI := coefficient_finite T
  exact (finite_rows_iff (W := coefficientSpace T)
    (fun j => Submodule.subset_span (Set.mem_range_self j)) P₀ start).symm

theorem sampled_of_poles (D : TensorLaw P B₀)
    (L : ExteriorTurns R B₀ P₀ A₀) (spaces : (L.orbit D A).testSpaces)
    (full : A.contains Y s) (cov : EuclideanRows P A T)
    (err : CollisionList Y s (A.poleEstimate R P₀ A₀ T)) :
    sampleMeasurements Y s P₀ A₀ A.read T := by
  have p := L.powers D full err
  have h := cov.compatible D L
  have u := p.map (fun _ _ _ e => (e.uniform h spaces).power)
  exact samples_moments_iff.mp (u.moments (cartesianTable d))

#print axioms XuGap.NativeSchwartz.coefficientSpace
#print axioms XuGap.NativeSchwartz.coefficient_finite
#print axioms XuGap.NativeSchwartz.sampledCovariance
#print axioms XuGap.NativeSchwartz.sampled_covariance_iff
#print axioms XuGap.NativeSchwartz.sampled_of_poles
end XuGap.NativeSchwartz
