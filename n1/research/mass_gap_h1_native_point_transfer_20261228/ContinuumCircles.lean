import XuGap.ContinuumGap
import D4Bridge.CountableOrbitGap

/-! Obtain the physical circle data directly from the tensor tests and pole estimates, for any separating spectator family. -/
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
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R} {B₀ : TensorBasis V}
variable {m d : ℕ} {A : TensorWindow B₀ m}
attribute [local instance] sphere_compact
attribute [local instance] angularHilbert_finite
attribute [local instance] poleAngles_compact
variable {I : Type} {P₀ : Separated I V} {A₀ : SiteData I V}
    {T : PolynomialRows V d m} {Y : SpecialTensor R} {s : V}
variable {l : V} {c : FinitePart}
variable [IsTopologicalGroup Λ] [BorelSpace Λ] [LocallyCompactSpace Λ] [SecondCountableTopology Λ]

omit [IsTopologicalGroup Λ] [BorelSpace Λ] [LocallyCompactSpace Λ] [SecondCountableTopology Λ] in
theorem circles_from_continuum (cap : CapLift Z.action)
    (D : TensorLaw P B₀) (a : TensorWard F B₀)
    (T₀ : SeparatedTests P P₀ A₀)
    (L : ExteriorTurns R B₀ P₀ A₀) (spaces : (L.orbit D A).testSpaces)
    (full : A.contains Y s) (cov : EuclideanRows P A T)
    (X : WilsonIdentity R (T.table.extend A.read) c s l)
    (err : CollisionList Y s (A.poleEstimate R P₀ A₀ T))
    (surface : SurfaceRemainders Y (cartesianModes d) (T.table.extend A.read) s) :
    PhysicalCircles C (C.mean s) := by
  have p := L.powers D full err
  have b := cov.compatible D L
  have u := p.map (fun _ _ _ e => (e.uniform b spaces).power)
  have e := (u.moments (cartesianTable d)).ordered euclideanFlows_axes
  exact X.circles T₀.ward e (T₀.translation euclideanFlows uniformAngle)
    ((cov.real D a).slots.extend euclideanFlows_axes) cap D.weights
    (D.content (W := a.rotation) rfl) (D.current (W := a.rotation) rfl) surface

#print axioms XuGap.NativeSchwartz.circles_from_continuum
end XuGap.NativeSchwartz
