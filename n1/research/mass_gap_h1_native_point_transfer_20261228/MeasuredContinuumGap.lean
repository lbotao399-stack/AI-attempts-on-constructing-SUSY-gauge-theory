import D4Bridge.FrameUniqueness
import D4Bridge.ContinuumCurrentGap

/-! Recover the full vacuum projection and joint support threshold in the continuum sector from the measured frame. -/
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
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {B₀ : TensorBasis V}
variable {m d : ℕ} {A : TensorWindow B₀ m}
attribute [local instance] sphere_compact
attribute [local instance] angularHilbert_finite
attribute [local instance] poleAngles_compact
variable {I : Type} {P₀ : Separated I V} {A₀ : SiteData I V}
    {T : PolynomialRows V d m} {s : V}
variable {l : V} {c : FinitePart}
variable [IsTopologicalGroup Λ] [BorelSpace Λ] [LocallyCompactSpace Λ] [SecondCountableTopology Λ]

theorem gap_from_measured_continuum {κ : ℝ}
    (det : slotDetection C) (cover : pointLabels C) (h : frameReadings C B B₀)
    (a : TensorWard F B₀) (k : C.realTests) (hk : κ ≠ 0) (charge : weakNormalization C κ)
    (T₀ : SeparatedTests (measuredFrame det cover h).2.1 P₀ A₀)
    (L : ExteriorTurns (measuredFrame det cover h).1 B₀ P₀ A₀)
    (spaces : (L.orbit (measuredFrame det cover h).2.2.2 A).testSpaces)
    (full : A.contains (measuredFrame det cover h).2.2.1 s)
    (cov : EuclideanRows (measuredFrame det cover h).2.1 A T)
    (X : WilsonIdentity (measuredFrame det cover h).1 (T.table.extend A.read) c s l)
    (err : CollisionList (measuredFrame det cover h).2.2.1 s (A.poleEstimate (measuredFrame det cover h).1 P₀ A₀ T))
    (surface : SurfaceRemainders (measuredFrame det cover h).2.2.1 (cartesianModes d) (T.table.extend A.read) s) :
    ∃ e : ℝ, 0 < e ∧ Z.fields.susy.P 0 Z.fields.vacuum = 0 ∧
      (∀ i, Z.fields.susy.Q i Z.fields.vacuum = 0 ∧ Z.fields.susy.bar i Z.fields.vacuum = 0) ∧
      J.HP e = 0 ∧
      (∀ v : H, J.cut e v = ⟪(Z.fields.vacuum : H),v⟫_ℂ • (Z.fields.vacuum : H)) ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ (0 ≤ p.1 ∧ e^2 ≤ p.1^2 - ‖p.2‖^2) := by
  exact gap_from_continuum_currents (measuredFrame det cover h).2.2.2 a k cover hk charge
    T₀ L spaces full cov X err surface

#print axioms XuGap.NativeSchwartz.gap_from_measured_continuum
end XuGap.NativeSchwartz
