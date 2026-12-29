import OddShell.OriginalInput

/-! One ordered table. Its scalar, identity and common prescription enter only at specialization. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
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

structure AngularReference (P : PointParity R) (s : V) where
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
  surface : SurfaceRemainders Y A O s
  central : R.act B.central = P.sign

variable {P : PointParity R} {s one : V}
attribute [local instance] AngularReference.norm AngularReference.inner

def AngularReference.full (a : AngularReference P s) (c : FinitePart)
    (X : WilsonIdentity R a.O c s one) : OriginalReferenceInput P where
  Y := a.Y
  α := a.α
  finite := a.finite
  ρ := a.ρ
  flows := a.flows
  E := a.E
  norm := a.norm
  inner := a.inner
  dim := a.dim
  A := a.A
  I := a.I
  sep := a.sep
  L := a.L
  O := a.O
  s := s
  ordered := a.ordered
  basis := a.basis
  E' := a.E'
  W' := a.W'
  I' := a.I'
  eg := a.eg
  em := a.em
  wg := a.wg
  wm := a.wm
  tests := a.tests
  φ := a.φ
  reference := a.reference
  probe := a.probe
  K := a.K
  action := a.action
  translation := a.translation
  O' := a.O
  one := one
  fp := c
  identity := X
  same := fun _ => rfl
  surface := a.surface
  central := a.central

#print axioms XuGap.NativeSchwartz.AngularReference
#print axioms XuGap.NativeSchwartz.AngularReference.full
end XuGap.NativeSchwartz
