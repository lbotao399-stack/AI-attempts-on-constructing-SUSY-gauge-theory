import PhysicalSector.Expansion

/-! Factor the full frozen H1 hypotheses through the short-distance inputs.
The sector theorem uses precisely this same final spectral implication. -/
noncomputable section
open MeasureTheory Filter Topology Set XuGap XuGap.NativeSchwartz
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace PhysicalSector

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R} {B₀ : TensorBasis V}
variable {m d : ℕ} {A : TensorWindow B₀ m}
attribute [local instance] sphere_compact
attribute [local instance] angularHilbert_finite
attribute [local instance] poleAngles_compact
variable {I : Type} {P₀ : Separated I V} {A₀ : SiteData I V}
    {T : PolynomialRows V d m} {Y : SpecialTensor R} {s : V}
variable {l : V} {c : FinitePart}
variable [IsTopologicalGroup Λ] [BorelSpace Λ] [LocallyCompactSpace Λ] [SecondCountableTopology Λ]
variable {U : SpinStress V} {κ : ℝ} {M : V →ₛₗ[starRingEnd ℂ] V}

set_option maxHeartbeats 1000000 in
theorem h1_expansion
    (D : TensorLaw P B₀) (a : TensorWard F B₀)
    (k : C.realTests) (kt : C.allTests) (names : C.exhausts)
    (hM : FieldDagger F M) (ht : ∀ x y, M (U x y) = U x.swap y.swap)
    (hk : κ ≠ 0) (ha : F.rightHook.StressIdentity U (Complex.I*κ))
    (norm : StressNormalization C U)
    (E₀ : SmoothSpectators C I) (T₀ : SeparatedTests P (E₀.separated P k kt) A₀)
    (L : ExteriorTurns R B₀ (E₀.separated P k kt) A₀) (spaces : (L.orbit D A).testSpaces)
    (full : A.contains Y s) (cov : EuclideanRows P A T)
    (X : WilsonIdentity R (T.table.extend A.read) c s l)
    (err : CollisionList Y s (A.poleEstimate R (E₀.separated P k kt) A₀ T))
    (surface : SurfaceRemainders Y (cartesianModes d) (T.table.extend A.read) s) :
    Expansion C U κ s l := by
  obtain ⟨cap⟩ := B.has_cap
  have rows := cov.compatible D L
  have powers := (L.powers D full err).map (fun _ _ _ e => (e.uniform rows spaces).power)
  have angles := (powers.moments (cartesianTable d)).ordered euclideanFlows_axes
  have sp := X.spatial T₀.ward angles (T₀.translation euclideanFlows uniformAngle)
    ((cov.real D a).slots.extend euclideanFlows_axes) cap D.weights
    (D.left (W := a.rotation) rfl) (surface.spatial X.source)
  exact Expansion.mk (W := a.rotation) D rfl k kt names hM ht hk ha norm _
    (surface.radial X.source cap P) sp

set_option maxHeartbeats 1000000 in
theorem canonical_h1
    (D : TensorLaw P B₀) (a : TensorWard F B₀)
    (k : C.realTests) (kt : C.allTests) (names : C.exhausts) (_N : AmbientNet Z.fields)
    (hM : FieldDagger F M) (ht : ∀ x y, M (U x y) = U x.swap y.swap)
    (hk : κ ≠ 0) (ha : F.rightHook.StressIdentity U (Complex.I*κ))
    (norm : StressNormalization C U)
    (E₀ : SmoothSpectators C I) (T₀ : SeparatedTests P (E₀.separated P k kt) A₀)
    (L : ExteriorTurns R B₀ (E₀.separated P k kt) A₀) (spaces : (L.orbit D A).testSpaces)
    (full : A.contains Y s) (cov : EuclideanRows P A T)
    (X : WilsonIdentity R (T.table.extend A.read) c s l)
    (err : CollisionList Y s (A.poleEstimate R (E₀.separated P k kt) A₀ T))
    (surface : SurfaceRemainders Y (cartesianModes d) (T.table.extend A.read) s) :
    ∃ e : ℝ, 0 < e ∧ Z.fields.susy.P 0 Z.fields.vacuum = 0 ∧
      (∀ i, Z.fields.susy.Q i Z.fields.vacuum = 0 ∧ Z.fields.susy.bar i Z.fields.vacuum = 0) ∧
      J.HP e = 0 ∧
      (∀ v : H, J.cut e v = ⟪(Z.fields.vacuum : H),v⟫_ℂ • (Z.fields.vacuum : H)) ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ (0 ≤ p.1 ∧ e^2 ≤ p.1^2 - ‖p.2‖^2) := by
  exact (h1_expansion D a k kt names hM ht hk ha norm E₀ T₀ L spaces full cov X err surface).spectrum

#print axioms PhysicalSector.h1_expansion
#print axioms PhysicalSector.canonical_h1
end PhysicalSector
