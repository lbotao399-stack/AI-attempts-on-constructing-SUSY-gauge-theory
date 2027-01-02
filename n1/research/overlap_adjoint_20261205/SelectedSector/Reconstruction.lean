import SelectedSector.Detect
import XuGap.NativeOriginalB7GroupedBasis948
import XuGap.OriginalAngularCartesian851Core

/-! Construct the ordered field table on the original Cartesian modes.
The grouping is essential. Individual coordinate monomials need not
be Lorentz covariant. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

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
    {M : Submodule ℂ (NativeCanonicalCoordinates d q k)}
    {L : SiteData I V}

variable (a : Interpolation (response p out (compactSpace d W R p out)))
    (law : TensorLaw P B₀) (hA : A.act = B₀.axis diagonalRate) (hs : R.act B.central = P.sign)
    (L : SiteData I V)

include law hA hs in
theorem compact_coefficients (t : ℝ) :
    (fun j => coefficients a L W j t) ∈
      nativeCovariantCoordinates P A (actualOriginalOrbital944 B d) out W.read :=
  ((compactSpace_iff _).mp (sampled a L W t).property).full law hA hs rfl

def reconstructed : WilsonTable (AngularHilbert d) V :=
  (nativeGroupedCoefficientTable P A (actualOriginalOrbital944 B d) out W.read
    (coefficients a L W) (compact_coefficients a law hA hs L)).extend W.read

theorem reconstructed_value (v w : V) (u : ModeInput d) (t : ℝ) :
    (reconstructed a law hA hs L).value v w u t =
    ((originalCoefficientTable out (coefficients a L W)).extend W.read).value v w u t :=
  nativeGroupedCoefficientTable_value _ _ _ _ _ _ _ _ _ _ _

theorem reconstructed_action :
    WilsonAction P A (actualOriginalOrbital944 B d) (reconstructed a law hA hs L) :=
  nativeGroupedCoefficientTable_action _ _ _ _ _ _ _

theorem reconstructed_integrable :
    (reconstructed a law hA hs L).integrable := by
  intro i t _
  exact (nativeGroupedCoefficientTable_continuous P A (actualOriginalOrbital944 B d)
    out W.read (coefficients a L W) (compact_coefficients a law hA hs L)
    (coefficients_continuous a L W) i).intervalIntegrable 0 t

variable {L}
theorem AngularTests.ordered (h : AngularTests p L W out (compactSpace d W R p out))
    (Y : SpecialTensor R) (s : V) (hW : CollisionSpace Y s (LinearMap.range W.restore)) :
    OrderedOPE Y (cartesianModes d) (reconstructed a law hA hs L) p L.angular s := by
  letI : IsProbabilityMeasure uniformAngle.μ := angularProbability_prob
  refine originalAngular_orderedFromRaw C Y s p L (cartesianModes d) (cartesianTable d)
    _ _ hW euclideanFlows_axes ?_
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ i
  obtain ⟨b,δ,hb,hδ,u⟩ := h.uniform a i x y
  refine ⟨b,δ,hb,hδ,?_⟩
  filter_upwards [u] with t ht
  apply Eventually.of_forall
  intro ω
  rw [reconstructed_value]
  exact ht ω

#print axioms XuGap.SelectedSector.compact_coefficients
#print axioms XuGap.SelectedSector.reconstructed
#print axioms XuGap.SelectedSector.reconstructed_value
#print axioms XuGap.SelectedSector.reconstructed_action
#print axioms XuGap.SelectedSector.reconstructed_integrable
#print axioms XuGap.SelectedSector.AngularTests.ordered
end XuGap.SelectedSector
