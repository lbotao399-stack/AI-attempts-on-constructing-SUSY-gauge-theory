import XuGap.IntegralGap
import XuGap.ExteriorStates

/-!
# Gap from local Euclidean spectator data with a time buffer

The same linear observations with spectator insertions occur in the
Ward identities and the short-distance coefficients. Their separation
property follows from cyclic probes, grading and the energy bounds.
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
variable {G : SphereFlows PlanePair} {ρ : SphereLaw}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (A : AngleModes ρ G E)
variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R} (Y : SpecialTensor R) (src : ScalarSource C s l)
    (hu : spinRay u 0 = 1)
variable {A} {m : ℕ} {W : PointRotation (F.rightHook.q (spinUnit 1))}
variable (U₀ : TensorReadout P W m) (O : SlotTable E V m) (a₀ : ModePolynomial A)
    (axes : G.coordinate)
variable {Y U₀ O a₀}
    (b₁ : SlotAction U₀ O a₀)
    (h : R.Weights) {c : FinitePart} {D : LeftCasimir P W}
    (X : WilsonIdentity R (O.extend U₀.read) c s l)
    (D₀ : DottedContent D) (a₁ : LeftCurrent W)
variable [IsTopologicalGroup Λ] [BorelSpace Λ] [LocallyCompactSpace Λ] [SecondCountableTopology Λ]
    (k : C.realTests)
variable {U : SpinStress V} {κ : ℝ} {M : V →ₛₗ[starRingEnd ℂ] V}
    (hM : FieldDagger F M) (ht : ∀ x y, M (U x y) = U x.swap y.swap)
    (hk : κ ≠ 0) (ha : F.rightHook.StressIdentity U (Complex.I*κ))

include axes b₁ h X D₀ a₁ k hM ht hk ha in
theorem MultipletChart.gap_from_exterior_moments
    (E₀ : ExteriorStates C I) (kt : C.allTests)
    (T₀ : SeparatedTests P (E₀.separated P k kt) A₀)
    (d : CollisionList Y s (SiteData.moments (E₀.separated P k kt) A₀ a₀ (O.extend U₀.read)))
    (surface : SurfaceRemainders Y A (O.extend U₀.read) s)
    (loc : BoundedLocality Z.fields) (ward : WardLocality Z.fields)
    (norm : StressNormalization C U) :
    ∃ e : ℝ, 0 < e ∧ J.HP e = 0 ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ e^2 ≤ p.1^2 - ‖p.2‖^2 := by
  exact MultipletChart.gap_from_angular_moments T₀ axes d b₁ h X D₀ a₁ k
    hM ht hk ha surface loc ward norm

include axes b₁ h X D₀ a₁ k hM ht hk ha in
theorem MultipletChart.gap_from_exterior_integrals
    (E₀ : ExteriorStates C I) (kt : C.allTests)
    (T₀ : SeparatedTests P (E₀.separated P k kt) A₀)
    (d : CollisionList Y s (SiteData.powerError (E₀.separated P k kt) A₀ A (O.extend U₀.read)))
    (surface : SurfaceRemainders Y A (O.extend U₀.read) s)
    (loc : BoundedLocality Z.fields) (ward : WardLocality Z.fields)
    (norm : StressNormalization C U) :
    ∃ e : ℝ, 0 < e ∧ J.HP e = 0 ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ e^2 ≤ p.1^2 - ‖p.2‖^2 := by
  exact MultipletChart.gap_from_angular_integrals T₀ axes d b₁ h X D₀ a₁ k
    hM ht hk ha surface loc ward norm

#print axioms XuGap.MultipletChart.gap_from_exterior_moments
#print axioms XuGap.MultipletChart.gap_from_exterior_integrals

end XuGap
