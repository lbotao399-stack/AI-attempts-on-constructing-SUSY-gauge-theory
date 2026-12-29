import D4Bridge.CollisionRepair
import D4Bridge.MomentRepair
import D4Bridge.StableSurface
import D4Bridge.FiniteAngularGap

/-! Exact covariance of the input rows is replaced by an exponentially decreasing covariance defect on the finite set of detecting scalar comparisons. -/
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
    [MeasurableSpace Λ] {B : SpinKinematics Z.action}
variable {m d : ℕ}
attribute [local instance] sphere_compact
attribute [local instance] angularHilbert_finite
attribute [local instance] poleAngles_compact
variable {I : Type} {P₀ : Separated I V} {A₀ : SiteData I V}
    {T : PolynomialRows V d m} {s : V}
variable {l : V} {c : FinitePart}
variable [IsTopologicalGroup Λ] [BorelSpace Λ] [LocallyCompactSpace Λ] [SecondCountableTopology Λ]

theorem gap_from_decaying_defects {κ : ℝ}
    (det : slotDetection C) (cover : pointLabels C) (h : orbitReadings C B)
    {A : TensorWindow (orbitBasis det cover h) m}
    (k : C.realTests) (hk : κ ≠ 0) (charge : weakNormalization C κ)
    (T₀ : SeparatedTests (orbitFrame det cover h).2.1 P₀ A₀)
    {scale : ℕ → ℝ} (pos : ∀ n, 0 < scale n) (hs : Tendsto scale atTop (𝓝 0))
    (fit : partnerFit F P₀ A₀ scale) (stress : physicalAnnularLaw F κ (orbitBasis det cover h) P₀ A₀ scale)
    (cov : approximateRows (orbitFrame det cover h).2.1 A P₀ T)
    (X : WilsonIdentity (orbitFrame det cover h).1 (T.table.extend A.read) c s l)
    (err : sampleMeasurements (orbitFrame det cover h).2.2.1 s P₀ A₀ A.read T)
    (surface : SurfaceRemainders (orbitFrame det cover h).2.2.1 (cartesianModes d) (T.table.extend A.read) s) :
    ∃ e : ℝ, 0 < e ∧ Z.fields.susy.P 0 Z.fields.vacuum = 0 ∧
      (∀ i, Z.fields.susy.Q i Z.fields.vacuum = 0 ∧ Z.fields.susy.bar i Z.fields.vacuum = 0) ∧
      J.HP e = 0 ∧
      (∀ v : H, J.cut e v = ⟪(Z.fields.vacuum : H),v⟫_ℂ • (Z.fields.vacuum : H)) ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ (0 ≤ p.1 ∧ e^2 ≤ p.1^2 - ‖p.2‖^2) := by
  obtain ⟨q,hq,hd⟩ := repair_rows cov
  exact gap_from_finite_angular_tests det cover h k hk charge T₀ pos hs fit stress
    ((sampled_covariance_iff P₀ 0).mpr hq) (identity_after_repair hd X)
    (measurements_after_repair hd err) (surface_after_repair q hd surface)

#print axioms XuGap.NativeSchwartz.gap_from_decaying_defects
end XuGap.NativeSchwartz
