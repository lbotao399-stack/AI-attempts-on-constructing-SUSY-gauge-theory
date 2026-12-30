import SelectedSector.TransportRay
import XuGap.NativeOriginalB7LinesFromSurface947

/-! The original construction of NativeOriginalB7LinesFromSurface947
with transport_ray for the physical group represented on the chart. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1500000

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {R : PointLorentz C B} (Y : SpecialTensor R)
    (p₀ : ∀ i j, C.HasParity false (F.J i j))
attribute [local instance] sphere_compact
variable {α : Type} {ρ : SphereLaw} {flows : SphereFlows α}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype α] {A : AngleModes ρ flows E}
    {I : Type} {P₀ : Separated I V} {L : I → ℝ → SpherePair V}
    {O : WilsonTable E V} {s one : V} {fp : FinitePart}
variable (d : OrderedOPE Y A O P₀ L s)
variable {P : PointParity R} {W : PointRotation (F.rightHook.q (spinUnit 1))}
    (probe : ProbeWard P P₀ L) {K₀ : OrbitalLift A B} (H₀ : WilsonAction P W K₀ O)
    (tr : AngularTranslation ρ flows F L)
    (cap : CapLift Z.action) (h : R.Weights) {D : LeftCasimir P W} (D₀ : DottedContent D)
variable (X : WilsonIdentity R O fp s one) (surface : SurfaceRemainders Y A O s)
variable (p : (nativeOriginalOldSpinMultiplet Y p₀).tensorFields)
    (hCent : R.act B.central=P.sign)
variable {E' W' I' : Type} [AddCommGroup E'] [Module ℂ E'] [AddCommGroup W'] [Module ℂ W']
    (T : RotationTests E')
    (φ : ∀ u, ∀ _hu : spinRay u 0 = 1, E' →ₗ[ℂ] V →ₗ[ℂ] W')
    (shell : ∀ u, ∀ hu : spinRay u 0 = 1,
      RotationShell ((nativeOriginalOldSpinMultiplet Y p₀).rotationFields hu) T (φ u hu) I')
    (cartan : ∀ u hu, (nativeOriginalOldSpinMultiplet Y p₀).cartan (shell u hu))

include d probe H₀ tr cap X surface hCent shell cartan in
/-- Both Wilson columns, with the same gradient and order on all transverse rays. -/
theorem lines_from_surface :
    ∀ w : Momentum, ‖w‖=1 → w 0=0 →
      ∃ (K : UnitGradient A.expansion (D₀.spin h) P₀ (H →L[ℂ] H)) (n : ℕ)
        (a : CommonCollision (nativeOriginalOldSpinMultiplet Y p₀) K fp one (C.mean s)),
        (let x := (1/2:ℝ) • spatialPart w
         ∀ j, WilsonAlong J n (K.ray (spinUnit j))
           (C.logN x s (F.oneForm (spaceVector x) (spinUnit j)))) ∧ a.rays p w s := by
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
    have same : a.U.word (conj u) = ray.mean.U := by
      exact nativeOriginalB7FromOrdered_words Y p₀ d H₀ h D₀ χ A.expansion ω G₀ u
    refine ⟨E',W',I',inferInstance,inferInstance,inferInstance,inferInstance,⟨?_⟩⟩
    exact transport_ray Y p₀ hu a p (B.rest hu) P h hCent ray.angular
      (shell u hu) (cartan u hu) ray.mean same ray.stabilizer ray.shared M.word M.order M.along

#print axioms XuGap.SelectedSector.lines_from_surface
end XuGap.SelectedSector
