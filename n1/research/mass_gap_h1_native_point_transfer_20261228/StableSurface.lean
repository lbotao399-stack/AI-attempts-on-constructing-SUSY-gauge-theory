import D4Bridge.SurfaceContinuity
import D4Bridge.StableCoefficients

/-! Use the same radial integrals and the same energy cutoffs for the corrected angular table. -/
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
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {B₀ : TensorBasis V} {R : PointLorentz C B}
    {P : PointParity R} {Y : SpecialTensor R}
variable {m d : ℕ} {A : TensorWindow B₀ m}
attribute [local instance] sphere_compact
attribute [local instance] angularHilbert_finite
open scoped TensorProduct
variable {I : Type} {P₀ : Separated I V} {A₀ : SiteData I V}
    {T : PolynomialRows V d m} {s : V}
variable {l : V} {c : FinitePart}

attribute [local instance] poleAngles_compact
variable {T' : PolynomialRows V d m} {L : V →ₗ[ℂ] SlotSpace m}

theorem surface_after_repair (q : Module.End ℂ (MomentRow V d m))
    (h : smallChange T (remapRows T q))
    (surface : SurfaceRemainders Y (cartesianModes d) (T.table.extend L) s) :
    SurfaceRemainders Y (cartesianModes d) ((remapRows T q).table.extend L) s :=
  surface_transfer (A := cartesianModes d) (O := T.table.extend L)
    (O' := (remapRows T q).table.extend L) surface
    (remap_integrable (T := T) (L := L) q surface.local_c)
    (small_values (T := T) (T' := remapRows T q) h L)

#print axioms XuGap.NativeSchwartz.surface_after_repair
end XuGap.NativeSchwartz
