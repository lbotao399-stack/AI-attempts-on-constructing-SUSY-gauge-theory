import XuGap.AmbientCausality
import XuGap.SmoothPoleGap
import XuGap.FieldNames

/-!
# The continuum implication using affiliation and field names

Open-region graded causality and the original point-field Ward action
supply all uses of locality on the generated bounded observations.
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
    {I : Type} {A₀ : SiteData I V}
attribute [local instance] sphere_compact
attribute [local instance] angularHilbert_finite
variable {d : ℕ}
variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R} (Y : SpecialTensor R) (src : ScalarSource C s l)
    (hu : spinRay u 0 = 1)
variable {m : ℕ} {W : PointRotation (F.rightHook.q (spinUnit 1))}
variable (U₀ : TensorReadout P W m) (T : PolynomialRows V d m)
variable {Y U₀ T} {H₀ : SpinTransport U₀}
    (cov : RealCovariance H₀ T)
    (h : R.Weights) {c : FinitePart} {D : LeftCasimir P W}
    (X : WilsonIdentity R (T.table.extend U₀.read) c s l)
    (D₀ : DottedContent D) (a₁ : LeftCurrent W)
variable [IsTopologicalGroup Λ] [BorelSpace Λ] [LocallyCompactSpace Λ] [SecondCountableTopology Λ]
    (k : C.realTests)
variable {U : SpinStress V} {κ : ℝ} {M : V →ₛₗ[starRingEnd ℂ] V}
    (hM : FieldDagger F M) (ht : ∀ x y, M (U x y) = U x.swap y.swap)
    (hk : κ ≠ 0) (ha : F.rightHook.StressIdentity U (Complex.I*κ))

include cov h X D₀ a₁ k hM ht hk ha in
theorem MultipletChart.gap_from_local_algebras
    (E₀ : SmoothSpectators C I) (kt : C.allTests)
    (T₀ : SeparatedTests P (E₀.separated P k kt) A₀)
    {Γ : Type} [TopologicalSpace Γ] [CompactSpace Γ]
    {G : PoleOrbit U₀.read (E₀.separated P k kt) A₀ Γ} (compat : G.compatible T)
    (spaces : G.testSpaces) (err : CollisionList Y s (G.powers T))
    (surface : SurfaceRemainders Y (cartesianModes d) (T.table.extend U₀.read) s)
    (N : AmbientNet Z.fields) (names : C.exhausts)
    (norm : StressNormalization C U) :
    ∃ e : ℝ, 0 < e ∧ J.HP e = 0 ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ e^2 ≤ p.1^2 - ‖p.2‖^2 := by
  exact MultipletChart.gap_from_smooth_pole cov h X D₀ a₁ k hM ht hk ha
    E₀ kt T₀ compat spaces err surface N.bounded names.ward norm

#print axioms XuGap.MultipletChart.gap_from_local_algebras

end XuGap
