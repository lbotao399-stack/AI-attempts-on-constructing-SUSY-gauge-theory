import SelectedSector.PhysicalTests
import SelectedSector.CrossTable

/-! The regulated signed energy tests can use a different
auxiliary angular truncation. At fixed physical equal-time directions
only the common scalar entries are compared. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R} {B₀ : TensorBasis V}
attribute [local instance] sphere_compact angularHilbert_finite
variable {d q k : ℕ} {W : TensorWindow B₀ q}
    {A : PointRotation (F.rightHook.q (spinUnit 1))}
variable {I : Type} {p : Separated I V} {out : Fin k → V}
    {M M' : Submodule ℂ (NativeCanonicalCoordinates d q k)}
    {L : SiteData I V}

variable {Y : SpecialTensor R} {s : V}

/-- The energy tables are indexed by the original ordered labels
and the cuts of the same spectrum. A supplied history may be a
dependent cutoff/period filter. -/
def Regulated (Y : SpecialTensor R) (s : V) (p : Separated I V) (L : SiteData I V)
    (W : TensorWindow B₀ q) : Prop :=
  ∃ (κ : Type) (l : Filter κ) (_ : l.NeBot) (T : EnergyPair.Tables κ V ι)
    (α : Type) (ρ : SphereLaw) (G : SphereFlows α)
    (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
    (U : AngleModes ρ G E) (O : SlotTable E V q),
    Equator p L W U O ∧ EnergyPair.Registered Y s l T ∧
      EnergyPair.FiniteSurface Y U (O.extend W.read) s l T

theorem Regulated.convert (reg : Regulated Y s p L W)
    (a : Interpolation (response p out (compactSpace d W R p out)))
    (law : TensorLaw P B₀) (hA : A.act = B₀.axis diagonalRate)
    (hs : R.act B.central = P.sign)
    (h : AngularTests p L W out (compactSpace d W R p out)) :
    SurfaceRemainders Y (cartesianModes d) (reconstructed a law hA hs L) s := by
  obtain ⟨κ,l,_,T,α,ρ,G,E,_,_,U,O,e,r,b⟩ := reg
  exact h.surface a law hA hs e r b

#print axioms XuGap.SelectedSector.Regulated
#print axioms XuGap.SelectedSector.Regulated.convert
end XuGap.SelectedSector
