import XuGap.NamedGap
import XuGap.SurfaceCircles

/-!
# The continuum conclusion with no external names or tests for the hook tensor

The choice of positive orientation is internal. The stress system,
graph locality, compact Ward variations and both circles are built
on the same field data.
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
variable {U : SpinStress V} {κ : ℝ} {M : V →ₛₗ[starRingEnd ℂ] V}
    (hM : FieldDagger F M) (ht : ∀ x y, M (U x y) = U x.swap y.swap)
    (hk : κ ≠ 0) (ha : F.rightHook.StressIdentity U (Complex.I*κ))

include p₀ d tr H₀ T h X D₀ a₁ k hM ht hk ha in
theorem MultipletChart.gap_from_local_fields
    (surface : SurfaceRemainders Y A O s)
    (loc : BoundedLocality Z.fields) (allNames : C.exhausts)
    (norm : StressNormalization C U) :
    ∃ e : ℝ, 0 < e ∧ J.HP e = 0 ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ e^2 ≤ p.1^2 - ‖p.2‖^2 := by
  have circles := X.circles p₀ d tr H₀ T h D₀ a₁ surface
  exact C.gap_of_named_fields B R.current T k X.mean_nonzero hM ht hk ha
    (Or.inl rfl) P circles loc allNames norm

#print axioms XuGap.MultipletChart.gap_from_local_fields

end XuGap
