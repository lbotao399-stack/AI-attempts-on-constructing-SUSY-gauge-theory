import OddShell.MeasuredRay
import OddShell.PhysicalFrame
import XuGap.NativeOriginalB7LinesFromReferencePacket948
import XuGap.TensorWeights

/-! As in NativeOriginalB7LinesFromSurface947, fix the gradient before choosing the ray. Derive the frame and its seven covariance identities on the same measured space. -/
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
    {O : WilsonTable E V} {s one : V} {fp : FinitePart}
variable (d : OrderedOPE Y A O P₀ L s)
variable {P : PointParity R} {B₀ : TensorBasis V}
variable {E' W' I' : Type} [AddCommGroup E'] [Module ℂ E'] [AddCommGroup W'] [Module ℂ W']
    {T : RotationTests E'} {φ : E' →ₗ[ℂ] V →ₗ[ℂ] W'}
    (Q : NativeMeasuredReferencePacket (I:=I') P B₀ T φ)
variable (probe : ProbeWard P P₀ L) {K₀ : OrbitalLift A B} (H₀ : WilsonAction P Q.point K₀ O)
    (tr : AngularTranslation ρ flows F L)
    (cap : CapLift Z.action)
variable (X : WilsonIdentity R O fp s one)
    (surface : SurfaceRemainders Y A O s)
variable (hCent : R.act B.central = P.sign)
    (det : slotDetection C)

include d probe H₀ tr cap X surface hCent det in
theorem measured_collision_lines (p : (nativeOriginalOldSpinMultiplet Y P.axial).tensorFields) :
    ∀ w : Momentum, ‖w‖ = 1 → w 0 = 0 →
      ∃ (K : UnitGradient A.expansion (Q.dotted.spin Q.law.weights) P₀ (H →L[ℂ] H))
        (n : ℕ) (a : CommonCollision (nativeOriginalOldSpinMultiplet Y P.axial)
          K fp one (C.mean s)),
        (let x := (1/2:ℝ) • spatialPart w
         ∀ j, WilsonAlong J n (K.ray (spinUnit j))
           (C.logN x s (F.oneForm (spaceVector x) (spinUnit j)))) ∧ a.rays p w s := by
  let h := Q.law.weights
  let p₀ := P.axial
  let D₀ := Q.dotted
  let D := Q.law.left (W := Q.point) Q.point_act
  intro w hw ht
  let ω : UnitSphere₃ := ⟨w,hw⟩
  have hω : ω.val 0=0 := ht
  obtain ⟨f,b⟩ := surface.spatial X.source ω hω
  obtain ⟨basis⟩ := f.realize X.source.scalar.1 (halfSite_ne hω)
  let G₀ := (A.column d.vector).pair basis (halfSite_ne hω)
  let χ := X.chiral d H₀ D
  let a := nativeOriginalB7FromOrdered Y p₀ d H₀ h D₀ χ A.expansion ω G₀
  refine ⟨G₀.data h D₀ χ A.expansion ω,G₀.order,a,?_,?_⟩
  · dsimp only
    intro j
    exact G₀.along (spinUnit j)
  · intro u hu orth
    have hp : ⟪ω.val,spinRay u⟫_ℝ=0 := orth
    obtain ⟨trace⟩ := b u hu hp
    let sheet := X.sheet probe hu d tr (B.rest hu) H₀ cap h hω hp trace D
    let ray := sheet.ray hω basis
    let rd := (surface.radial X.source cap P).inputs cap X.source P
    obtain ⟨M⟩ := rd (halfSite ω) (halfSite_norm hω) u hu (halfSite_normal hω hp)
    have eq : a.U.word (conj u) = ray.mean.U := by
      exact nativeOriginalB7FromOrdered_words Y p₀ d H₀ h D₀ χ A.expansion ω G₀ u
    obtain ⟨e,he⟩ := measured_dotted_frame Q.law Y det u hu
    refine ⟨E',W',I',inferInstance,inferInstance,inferInstance,inferInstance,⟨?_⟩⟩
    have reads := nativeOriginalCompactDotted_fields Y p₀ hu e
      he.left he.right he.current he.anomaly he.adjoint he.tensor
    let shell := nativeOriginalRayShellFromReference Y p₀ Q.shell hu e reads
    have cartan := nativeOriginalRayShellFromReference_cartan Y p₀ Q.law Q.shell hu e
      (nativeInverseDottedFrame u) reads he.pure Q.cartan Q.rotation
    exact measured_tensor_ray Y p₀ hu a p (B.rest hu) P h Q.law hCent ray.angular
      shell cartan ray.mean eq ray.stabilizer ray.shared M.word M.order M.along

#print axioms XuGap.NativeSchwartz.measured_collision_lines
end XuGap.NativeSchwartz
