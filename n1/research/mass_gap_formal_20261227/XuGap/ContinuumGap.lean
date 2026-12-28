import XuGap.AmbientGap
import XuGap.WindowPowers
import XuGap.SectorWard
import XuGap.VacuumCut

/-!
# The continuum implication of Xu §8 in one physical vacuum sector

The group action, charge algebra, translated fields and vacuum belong
to one sector. The Euclidean products, spacelike bounds and scalar
identity use one common finite expansion. The original unscaled Ward
data enter before the limiting arguments. Every spectral conclusion
uses the same positive threshold.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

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

theorem MultipletChart.gap_from_continuum
    (D : TensorLaw P B₀) (a : TensorWard F B₀)
    (k : C.realTests) (kt : C.allTests) (names : C.exhausts) (N : AmbientNet Z.fields)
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
  obtain ⟨e,he,hp,hr,hm⟩ :=
    MultipletChart.gap_from_local_algebras (cov.real D a) D.weights X
      (D.content (W := a.rotation) rfl) (D.current (W := a.rotation) rfl) k hM ht hk ha
      E₀ kt T₀ (cov.compatible D L) spaces (L.powers D full err) surface N names norm
  refine ⟨e,he,Z.ground_energy,Z.vacuum_susy,hp,?_,hr,?_⟩
  · intro v
    rw [J.cut_kernel he.le v (by rw [hp]; rfl),
      J.vacuum_projection _ Z.fields.normalized Z.ground Z.unique]
  intro p h
  exact (hm p h).imp_right fun m => ⟨(norm_nonneg _).trans (J.support_future p h),m⟩

#print axioms XuGap.MultipletChart.gap_from_continuum

end XuGap
