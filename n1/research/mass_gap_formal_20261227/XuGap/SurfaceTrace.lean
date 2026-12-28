import XuGap.SurfaceRemainders

/-!
# The current trace and both gradient components from cut inequalities
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}

variable {C} {u z : WeylPair} {s l v w a b : V} {t : ℝ}
    {I : Type} {P₀ : Separated I V} {L : I → ℝ → SpherePair V}
attribute [local instance] sphere_compact
variable {α : Type} {G : SphereFlows α} {ρ : SphereLaw}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (A : AngleModes ρ G E)
variable [Fintype α]
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R} (Y : SpecialTensor R) (src : ScalarSource C s l)
    (p₀ : ProbeWard P P₀ L) (hu : spinRay u 0 = 1)
variable (O : WilsonTable E V)
variable {ω : UnitSphere₃} {p : ℂ × E}
variable {A O Y} (hw : ω.val 0 = 0) (hp : ⟪ω.val,spinRay u⟫_ℝ = 0) (T : CapLift Z.action)
variable (W : SurfaceRemainders Y A O s)

include W src hw hu hp in
omit [FiniteDimensional ℂ E] [Fintype α] in
theorem SurfaceRemainders.trace :
    Nonempty (SpacelikeTrace C (halfSite ω) s u (O.rayValue A ω s (F.rayCurrent u))) := by
  have k := C.annular_current (halfSite_ne hw) src.scalar.1 u
  obtain ⟨m,D,b,δ,hd,e⟩ := (W.current ω hw u hu hp).witness k
  exact ⟨m,D,⟨b,δ,hd,e.mono fun _ h => h.1⟩,e.mono fun _ h => h.2⟩

include W src hw in
omit [FiniteDimensional ℂ E] [Fintype α] in
theorem SurfaceRemainders.basis : ShortGradient C (halfSite ω) s := by
  intro i
  let v := F.oneForm (spaceVector (halfSite ω)) (spinUnit i)
  have k := C.annular_N src.scalar.1
    (F.oneForm_odd (spaceVector (halfSite ω)) (spinUnit i)) (halfSite_ne hw)
  exact (W.gradient ω hw i).short (radialSeries O.c)
    (O.difference s v (1,A.eval ω)) W.local_c.radial (fun t => WilsonTable.gradient_sum t) k

include W src in
omit [FiniteDimensional ℂ E] [Fintype α] in
theorem SurfaceRemainders.spatial : O.spatial A C s := by
  intro ω hw
  exact ⟨W.basis src hw,fun u hu hp => W.trace src hu hw hp⟩

#print axioms XuGap.SurfaceRemainders.trace
#print axioms XuGap.SurfaceRemainders.basis
#print axioms XuGap.SurfaceRemainders.spatial

end XuGap
