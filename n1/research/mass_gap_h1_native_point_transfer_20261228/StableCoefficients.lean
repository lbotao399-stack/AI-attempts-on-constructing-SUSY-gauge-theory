import D4Bridge.RowValues
import XuGap.RadialTable

/-! The radial functions, index set and hence interval integrability are unchanged literally. -/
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

theorem series_integrable (T : PolynomialRows V d m) (L : V →ₗ[ℂ] SlotSpace m) :
    (T.table.extend L).integrable ↔
      ∀ (j : Fin T.n) (t : ℝ), 0 ≤ t → IntervalIntegrable (T.c j) volume 0 t :=
  Iff.rfl

theorem remap_integrable (q : Module.End ℂ (MomentRow V d m))
    (h : (T.table.extend L).integrable) :
    ((remapRows T q).table.extend L).integrable := by
  rw [series_integrable] at h ⊢
  exact h

#print axioms XuGap.NativeSchwartz.series_integrable
#print axioms XuGap.NativeSchwartz.remap_integrable
end XuGap.NativeSchwartz
