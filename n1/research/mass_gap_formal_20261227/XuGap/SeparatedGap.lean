import XuGap.SeparatedTests
import XuGap.FiniteSlotGap

/-!
# Gap implication with ordinary Euclidean site derivatives and four odd variations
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
    {I : Type} {P₀ : Separated I V} {A₀ : SiteData I V}
attribute [local instance] sphere_compact
variable {G : SphereFlows PlanePair} {ρ : SphereLaw}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (A : AngleModes ρ G E)
variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R} (Y : SpecialTensor R) (src : ScalarSource C s l)
    (T₀ : SeparatedTests P P₀ A₀) (hu : spinRay u 0 = 1)
variable {A} {m : ℕ} {W : PointRotation (F.rightHook.q (spinUnit 1))}
variable (U₀ : TensorReadout P W m) (O : SlotTable E V m) (a₀ : ModePolynomial A)
    (axes : G.coordinate)
variable {Y U₀ O a₀} (d : OrderedOPE Y A (O.extend U₀.read) P₀ A₀.angular s)
    (b₁ : SlotAction U₀ O a₀)
    (h : R.Weights) {c : FinitePart} {D : LeftCasimir P W}
    (X : WilsonIdentity R (O.extend U₀.read) c s l)
    (D₀ : DottedContent D) (a₁ : LeftCurrent W)
variable [IsTopologicalGroup Λ] [BorelSpace Λ] [LocallyCompactSpace Λ] [SecondCountableTopology Λ]
    (k : C.realTests)
variable {U : SpinStress V} {κ : ℝ} {M : V →ₛₗ[starRingEnd ℂ] V}
    (hM : FieldDagger F M) (ht : ∀ x y, M (U x y) = U x.swap y.swap)
    (hk : κ ≠ 0) (ha : F.rightHook.StressIdentity U (Complex.I*κ))

include T₀ d axes b₁ h X D₀ a₁ k hM ht hk ha in
theorem MultipletChart.gap_from_separated_tests
    (surface : SurfaceRemainders Y A (O.extend U₀.read) s)
    (loc : BoundedLocality Z.fields) (ward : WardLocality Z.fields)
    (norm : StressNormalization C U) :
    ∃ e : ℝ, 0 < e ∧ J.HP e = 0 ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ e^2 ≤ p.1^2 - ‖p.2‖^2 := by
  exact MultipletChart.gap_from_tensor_slots T₀.ward axes d (T₀.translation G ρ) b₁ h X D₀ a₁
    k hM ht hk ha surface loc ward norm

#print axioms XuGap.MultipletChart.gap_from_separated_tests

end XuGap
