import D4Bridge.PartnerGap
import D4Bridge.OrbitFrame

/-! Use the reconstructed frame on the original point chart. The chosen window, angular data and analytic estimates still refer to that same frame. -/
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

theorem gap_from_orbit_frame {κ : ℝ}
    (det : slotDetection C) (cover : pointLabels C) (h : orbitReadings C B)
    {A : TensorWindow (orbitBasis det cover h) m}
    (k : C.realTests) (hk : κ ≠ 0) (charge : weakNormalization C κ)
    (T₀ : SeparatedTests (orbitFrame det cover h).2.1 P₀ A₀)
    {scale : ℕ → ℝ} (pos : ∀ n, 0 < scale n) (hs : Tendsto scale atTop (𝓝 0))
    (fit : partnerFit F P₀ A₀ scale) (stress : physicalAnnularLaw F κ (orbitBasis det cover h) P₀ A₀ scale)
    (L : ExteriorTurns (orbitFrame det cover h).1 (orbitBasis det cover h) P₀ A₀)
    (spaces : (L.orbit (orbitFrame det cover h).2.2.2 A).testSpaces)
    (full : A.contains (orbitFrame det cover h).2.2.1 s)
    (cov : EuclideanRows (orbitFrame det cover h).2.1 A T)
    (X : WilsonIdentity (orbitFrame det cover h).1 (T.table.extend A.read) c s l)
    (err : CollisionList (orbitFrame det cover h).2.2.1 s (A.poleEstimate (orbitFrame det cover h).1 P₀ A₀ T))
    (surface : SurfaceRemainders (orbitFrame det cover h).2.2.1 (cartesianModes d) (T.table.extend A.read) s) :
    ∃ e : ℝ, 0 < e ∧ Z.fields.susy.P 0 Z.fields.vacuum = 0 ∧
      (∀ i, Z.fields.susy.Q i Z.fields.vacuum = 0 ∧ Z.fields.susy.bar i Z.fields.vacuum = 0) ∧
      J.HP e = 0 ∧
      (∀ v : H, J.cut e v = ⟪(Z.fields.vacuum : H),v⟫_ℂ • (Z.fields.vacuum : H)) ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ (0 ≤ p.1 ∧ e^2 ≤ p.1^2 - ‖p.2‖^2) := by
  exact gap_from_partner_measurements det cover (orbit_frame_read det cover h)
    k hk charge T₀ pos hs fit stress L spaces full cov X err surface

#print axioms XuGap.NativeSchwartz.gap_from_orbit_frame
end XuGap.NativeSchwartz
