import OddShell.MeasuredLines
import OddShell.MeasuredUnit
import XuGap.OddCurlFromCircles

/-! The original B7 result on both orientations from a single measured reference, with no spin matrix injectivity. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 1800000
set_option maxRecDepth 5400

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {R : PointLorentz C B} (Y : SpecialTensor R)
attribute [local instance] sphere_compact
variable {α : Type} {ρ : SphereLaw} {flows : SphereFlows α}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype α] {A : AngleModes ρ flows E}
    {I : Type} {P₀ : Separated I V} {L : I → ℝ → SpherePair V}
    {O O' : WilsonTable E V} {s one : V} {fp : FinitePart}
variable (d : OrderedOPE Y A O P₀ L s)
variable {P : PointParity R} {B₀ : TensorBasis V}
variable {E' W' I' : Type} [AddCommGroup E'] [Module ℂ E'] [AddCommGroup W'] [Module ℂ W']
    {T : RotationTests E'} {φ : E' →ₗ[ℂ] V →ₗ[ℂ] W'}
    (Q : NativeMeasuredReferencePacket (I:=I') P B₀ T φ)
variable (probe : ProbeWard P P₀ L) {K₀ : OrbitalLift A B} (H₀ : WilsonAction P Q.point K₀ O)
    (tr : AngularTranslation ρ flows F L)
    (cap : CapLift Z.action)
variable (X : WilsonIdentity R O' fp s one)
    (same : ∀ t, O'.value s s (1,0) t = O.value s s (1,0) t) (surface : SurfaceRemainders Y A O s)
variable (hCent : R.act B.central = P.sign)
    (det : slotDetection C)

include d probe H₀ tr cap X same surface hCent det in
theorem measured_reference_circles :
    C.mean s ≠ 0 ∧ PhysicalCircles C (C.mean s) := by
  have p : (nativeOriginalOldSpinMultiplet Y P.axial).tensorFields := tensor_word_sum R Q.law
  have even := nativeOriginalB7_statistics Y P.axial (P := P) hCent
  have odd := nativeOriginalB7_oddStatistics Y P.axial (P := P) hCent
  have unit : ScalarIdentity F one := ⟨X.source.identity.1,X.source.constant⟩
  have sc : PointScalar F s := ⟨X.source.scalar.1,X.source.smears⟩
  have lines := measured_collision_lines Y d Q probe H₀ tr cap
    (nativeWilsonIdentity_same P₀ fp O' O s X same) surface hCent det p
  refine ⟨X.mean_nonzero,nativeOriginalB7_physicalCircles (Ω := UnitSphere₃)
    (E₀ := E) (E₁ := E) (I := I) (nativeOriginalOldSpinMultiplet Y P.axial)
    p even odd (point_charge R) cap unit (scalar_source_unit C X.source) sc X.scalar rfl ?_⟩
  intro w hw ht
  obtain ⟨K,n,a,hcol,hray⟩ := lines w hw ht
  exact ⟨A.expansion,Q.dotted.spin Q.law.weights,P₀,K,fp,n,a,hcol,hray⟩

#print axioms XuGap.NativeSchwartz.measured_reference_circles
end XuGap.NativeSchwartz
