import D4Bridge.ContinuumCircles
import D4Bridge.CurrentProfile
import D4Bridge.DetectedSpectators
import D4Bridge.BasisPolynomials

/-! The full continuum conclusion using the measured current and a weak normalization on vacuum words. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped InnerProductSpace ComplexConjugate ENNReal Classical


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

theorem gap_from_continuum_currents {κ : ℝ}
    (D : TensorLaw P B₀) (a : TensorWard F B₀)
    (k : C.realTests) (cover : pointLabels C)
    (hk : κ ≠ 0) (charge : weakNormalization C κ)
    (T₀ : SeparatedTests P P₀ A₀)
    (L : ExteriorTurns R B₀ P₀ A₀) (spaces : (L.orbit D A).testSpaces)
    (full : A.contains Y s) (cov : EuclideanRows P A T)
    (X : WilsonIdentity R (T.table.extend A.read) c s l)
    (err : CollisionList Y s (A.poleEstimate R P₀ A₀ T))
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
  have par := labels_parity P.label
  obtain ⟨e,he,hp,hr,hm⟩ := gap_of_current_circles C B R.current X.mean_nonzero cap k circ hk
    (ward_of_tests (tests_of_points cover) par)
    (physicalStress C par κ (weak_ordinary C par κ charge))
  refine ⟨e,he,Z.ground_energy,Z.vacuum_susy,hp,?_,hr,?_⟩
  · intro v
    rw [J.cut_kernel he.le v (by rw [hp]; rfl),
      J.vacuum_projection _ Z.fields.normalized Z.ground Z.unique]
  intro p h
  exact (hm p h).imp_right fun m => ⟨(norm_nonneg _).trans (J.support_future p h),m⟩

#print axioms XuGap.NativeSchwartz.gap_from_continuum_currents
end XuGap.NativeSchwartz
