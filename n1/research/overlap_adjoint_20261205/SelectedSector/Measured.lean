import SelectedSector.RightFrame
import SelectedSector.Surface
import XuGap.NativeOriginalB7LinesFromReferencePacket948
import XuGap.TensorWeights

/-! A single measured reference shell suffices for both lines.
The spin transformations, their actions and the boost weights
are derived on the common physical field space. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 2000000

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {R : PointLorentz C B} (Y : SpecialTensor R)
    (p₀ : ∀ i j,C.HasParity false (F.J i j))
attribute [local instance] sphere_compact
variable {α : Type} {ρ : SphereLaw} {flows : SphereFlows α}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype α] {A : AngleModes ρ flows E}
    {I : Type} {P₀ : Separated I V} {L : I → ℝ → SpherePair V}
    {O : WilsonTable E V} {s one : V} {fp : FinitePart}
variable (d : OrderedOPE Y A O P₀ L s)
variable {P : PointParity R} {B₀ : TensorBasis V}
variable {E' W' I' : Type} [AddCommGroup E'] [Module ℂ E'] [AddCommGroup W'] [Module ℂ W']
    {T : RotationTests E'} {φ : E' →ₗ[ℂ] V →ₗ[ℂ] W'}
    (Q : NativeMeasuredReferencePacket (I:=I') P B₀ T φ)
variable (probe : ProbeWard P P₀ L) {K₀ : OrbitalLift A B} (H₀ : WilsonAction P Q.point K₀ O)
    (tr : AngularTranslation ρ flows F L)
    (cap : CapLift Z.action)
variable (X : WilsonIdentity R O fp s one) (surface : SurfaceRemainders Y A O s)
    (p : (nativeOriginalOldSpinMultiplet Y p₀).tensorFields)
    (hCent : R.act B.central = P.sign) (hx : ∀ g, R.act g F.X = F.X)
    (hx' : ∀ g, R.act g F.Xstar = F.Xstar)

include d probe H₀ tr cap X surface hCent hx hx' in
theorem measured_lines :
    ∀ w : Momentum, ‖w‖=1 → w 0=0 →
      ∃ (K : UnitGradient A.expansion (Q.dotted.spin Q.law.weights) P₀ (H →L[ℂ] H)) (n : ℕ)
        (a : CommonCollision (nativeOriginalOldSpinMultiplet Y p₀) K fp one (C.mean s)),
        (let x := (1/2:ℝ) • spatialPart w
         ∀ j, WilsonAlong J n (K.ray (spinUnit j))
           (C.logN x s (F.oneForm (spaceVector x) (spinUnit j)))) ∧ a.rays p w s := by
  let a := fun u (hu : spinRay u 0 = 1) => RightFrame.inverse Q.law Y hu
  have h (u) (hu : spinRay u 0 = 1) :=
    nativeOriginalCompactDotted_fields Y p₀ hu (a u hu).e (a u hu).left
      (a u hu).right (a u hu).current ((a u hu).fixed _ hx)
      ((a u hu).fixed _ hx') (a u hu).quartic
  apply lines_from_surface Y p₀ d probe H₀ tr cap Q.law.weights Q.dotted X surface p hCent
    T (fun u hu => commonPullMiddle (a u hu).e φ)
    (fun u hu => nativeOriginalRayShellFromReference Y p₀ Q.shell hu (a u hu).e (h u hu))
  intro u hu
  exact nativeOriginalRayShellFromReference_cartan Y p₀ Q.law Q.shell hu
    (a u hu).e (nativeInverseDottedFrame u) (h u hu) (a u hu).pure Q.cartan Q.rotation

#print axioms XuGap.SelectedSector.measured_lines
end XuGap.SelectedSector
