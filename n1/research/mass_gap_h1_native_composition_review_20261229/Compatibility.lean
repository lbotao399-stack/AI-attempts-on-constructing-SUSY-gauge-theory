import D4Bridge.PartnerGap

/-!
Applicability tests for the frozen continuum signature.
These are review checks of imported theorems. They are outside the
pinned proof tree, the official XuGap library and both score registries.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz.CompositionReview

set_option maxHeartbeats 1000000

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

/-- Check both directions with the current tensor, the measured labels and
the very same Hilbert space. No countability restriction on the original V. -/
theorem component_check {v : ℂ}
    (k : C.realTests) (hv : v ≠ 0) (circ : PhysicalCircles C v)
    (hM : FieldDagger F M) (ht : ∀ x y, M (U x y) = U x.swap y.swap)
    (hk : κ ≠ 0) (ha : F.rightHook.StressIdentity U (Complex.I*κ))
    (norm : StressNormalization C U)
    (R₀ : PointLorentz C B) (p : TripleIndex) :
    let D := Z.tensorFamily (C.hookNames U κ Complex.I) p
    ∃ r : ℝ, 0 ≤ r ∧
      (∀ E : ℝ, 0 < E → E ≤ 1/8 → ‖D E‖ ≤ r*E^5) ∧
      StrictVacuum D Z.fields.vacuum ∧
      ∀ E, 0 < E → E ≤ 1/8 → ∀ n : ℕ,
        ‖Z.shell.innerCut D E n‖ ≤ r*E^5*(1/2:ℝ)^(3*n) := by
  obtain ⟨cap⟩ := B.has_cap
  obtain ⟨d,d'⟩ := circ.both cap k (S:=1)
  obtain ⟨P₁⟩ := F.small_core U M
  let i := C.hookNames U κ Complex.I
  have h := C.names_hook U norm.even κ Complex.I
  exact component_of_pair (C.wordChart P₁) hv
    (by rw [C.word_primary]; exact d)
    (by rw [C.word_secondary]; exact d')
    (restrict_pair P₁ (hM.both ht hk ha)) (.inl rfl) B
    (C.word_covariance P₁ R₀.current) i (C.word_test P₁ i h) P₁.small p

/-- Specialize the native measured-circle proof to the declared stress,
its actual weak translation reading and the canonical even names.
The ambient net is not used. -/
theorem without_net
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
    ∃ e : ℝ, 0 < e ∧ Z.fields.susy.P 0 Z.fields.vacuum = 0 ∧
      (∀ i, Z.fields.susy.Q i Z.fields.vacuum = 0 ∧ Z.fields.susy.bar i Z.fields.vacuum = 0) ∧
      J.HP e = 0 ∧
      (∀ v : H, J.cut e v = ⟪(Z.fields.vacuum : H),v⟫_ℂ • (Z.fields.vacuum : H)) ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ (0 ≤ p.1 ∧ e^2 ≤ p.1^2 - ‖p.2‖^2) := by
  obtain ⟨cap⟩ := B.has_cap
  have circ := circles_from_continuum cap D a T₀ L spaces full cov X err surface
  let i := C.hookNames U κ Complex.I
  have matchTest := C.names_hook U norm.even κ Complex.I
  have stress : StressSystem Z.fields i := norm.realize P i matchTest (.inl rfl)
  obtain ⟨e,he,hp,hr,hm⟩ := gap_of_measured_circles C B R.current X.mean_nonzero
    cap k circ hM ht hk ha (.inl rfl) i matchTest names.ward stress
  refine ⟨e,he,Z.ground_energy,Z.vacuum_susy,hp,?_,hr,?_⟩
  · intro v
    rw [J.cut_kernel he.le v (by rw [hp]; rfl),
      J.vacuum_projection _ Z.fields.normalized Z.ground Z.unique]
  intro p h
  exact (hm p h).imp_right fun m => ⟨(norm_nonneg _).trans (J.support_future p h),m⟩

/-- Exact signature of XuGap.MultipletChart.gap_from_continuum.
Use the native theorem above, independently of the official proof. -/
theorem official_signature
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
  exact without_net D a k kt names hM ht hk ha norm E₀ T₀ L spaces full cov X err surface

#print axioms XuGap.StressNormalization.realize
#print axioms XuGap.NativeSchwartz.CompositionReview.component_check
#print axioms XuGap.NativeSchwartz.CompositionReview.without_net
#print axioms XuGap.NativeSchwartz.CompositionReview.official_signature

end XuGap.NativeSchwartz.CompositionReview
