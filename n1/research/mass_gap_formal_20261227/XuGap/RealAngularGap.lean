import XuGap.OrbitPower
import XuGap.SpinTransport
import XuGap.CartesianGap

/-!
# From a real Euclidean tensor expansion and fixed shape tests to both gap conclusions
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
theorem MultipletChart.gap_from_real_covariance
    (E₀ : ExteriorStates C I) (kt : C.allTests)
    (T₀ : SeparatedTests P (E₀.separated P k kt) A₀)
    (err : CollisionList Y s (T.errors U₀.read (E₀.separated P k kt) A₀))
    (surface : SurfaceRemainders Y (cartesianModes d) (T.table.extend U₀.read) s)
    (loc : BoundedLocality Z.fields) (ward : WardLocality Z.fields)
    (norm : StressNormalization C U) :
    ∃ e : ℝ, 0 < e ∧ J.HP e = 0 ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ e^2 ≤ p.1^2 - ‖p.2‖^2 := by
  exact MultipletChart.gap_from_cartesian_integrals cov.slots h X D₀ a₁ k hM ht hk ha
    E₀ kt T₀ (err.map (fun _ _ _ e => e.power)) surface loc ward norm

#print axioms XuGap.MultipletChart.gap_from_real_covariance

end XuGap
