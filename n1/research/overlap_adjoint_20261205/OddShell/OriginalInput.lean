import OddShell.MeasuredCircles

/-! The original sector inputs grouped before specializing the quotient. In particular, there is one measured reference shell and one scalar pair. -/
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
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
attribute [local instance] sphere_compact

structure OriginalReferenceInput (P : PointParity R) where
  Y : SpecialTensor R
  α : Type
  [finite : Fintype α]
  ρ : SphereLaw
  flows : SphereFlows α
  E : Type
  [norm : NormedAddCommGroup E]
  [inner : InnerProductSpace ℂ E]
  [dim : FiniteDimensional ℂ E]
  A : AngleModes ρ flows E
  I : Type
  sep : Separated I V
  L : I → ℝ → SpherePair V
  O : WilsonTable E V
  s : V
  ordered : OrderedOPE Y A O sep L s
  basis : TensorBasis V
  E' : Type
  W' : Type
  I' : Type
  [eg : AddCommGroup E']
  [em : Module ℂ E']
  [wg : AddCommGroup W']
  [wm : Module ℂ W']
  tests : RotationTests E'
  φ : E' →ₗ[ℂ] V →ₗ[ℂ] W'
  reference : NativeMeasuredReferencePacket (I := I') P basis tests φ
  probe : ProbeWard P sep L
  K : OrbitalLift A B
  action : WilsonAction P reference.point K O
  translation : AngularTranslation ρ flows F L
  O' : WilsonTable E V
  one : V
  fp : FinitePart
  identity : WilsonIdentity R O' fp s one
  same : ∀ t, O'.value s s (1,0) t = O.value s s (1,0) t
  surface : SurfaceRemainders Y A O s
  central : R.act B.central = P.sign

variable {P : PointParity R}

theorem OriginalReferenceInput.circles (q : OriginalReferenceInput P)
    (cap : CapLift Z.action) (det : slotDetection C) :
    C.mean q.s ≠ 0 ∧ PhysicalCircles C (C.mean q.s) := by
  letI := q.finite
  letI := q.norm
  letI := q.inner
  letI := q.dim
  letI := q.eg
  letI := q.em
  letI := q.wg
  letI := q.wm
  exact measured_reference_circles q.Y q.ordered q.reference q.probe q.action q.translation
    cap q.identity q.same q.surface q.central det

#print axioms XuGap.NativeSchwartz.OriginalReferenceInput
#print axioms XuGap.NativeSchwartz.OriginalReferenceInput.circles
end XuGap.NativeSchwartz
