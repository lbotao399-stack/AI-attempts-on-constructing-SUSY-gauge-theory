import XuGap.SurfaceGap

/-!
# The two-dimensional circle inputs from the ordered Wilson remainders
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
variable {A O Y} (d : OrderedOPE Y A O P₀ L s)
variable (tr : AngularTranslation ρ G F L)
variable {W : PointRotation (F.rightHook.q (spinUnit 1))}
    {K : OrbitalLift A B} {D : LeftCasimir P W} {r : RestAxes B u}
    {j : Fin O.n} {g : Λ} {b₀ c₀ : ℂ} {ξ : Momentum → V}
variable (H₀ : WilsonAction P W K O) (hs : ∀ g, R.act g s = s)
variable (r)
variable (T : CapLift Z.action)
variable (h : R.Weights) {ω : UnitSphere₃}
    (hw : ω.val 0 = 0) (hp : ⟪ω.val,spinRay u⟫_ℝ = 0)
variable {c : FinitePart}
variable (X : WilsonIdentity R O c s l)
variable (D₀ : DottedContent D) (a₁ : LeftCurrent W)
variable [IsTopologicalGroup Λ] [BorelSpace Λ] [LocallyCompactSpace Λ] [SecondCountableTopology Λ]
    (k : C.realTests)


include X in
omit [FiniteDimensional ℂ E] [IsTopologicalGroup Λ] [BorelSpace Λ] [LocallyCompactSpace Λ] [SecondCountableTopology Λ] in
theorem WilsonIdentity.mean_nonzero : C.mean s ≠ 0 := by
  intro e
  exact X.nonzero (by simp [e])

include p₀ d tr H₀ T h X D₀ a₁ in
omit [IsTopologicalGroup Λ] [BorelSpace Λ] [LocallyCompactSpace Λ] [SecondCountableTopology Λ] in
theorem WilsonIdentity.circles (surface : SurfaceRemainders Y A O s) :
    PhysicalCircles C (C.mean s) := by
  have sp := (X.spatial p₀ d tr H₀ T h D (surface.spatial X.source)).euclidean
  have rd := (surface.radial X.source T P).inputs T X.source P
  have seg := sp.oriented D₀ T a₁ rd
  have g := seg.axial R.current P.axial
  exact (seg.matches X.source g).physical X.source T g

#print axioms XuGap.WilsonIdentity.mean_nonzero
#print axioms XuGap.WilsonIdentity.circles

end XuGap
