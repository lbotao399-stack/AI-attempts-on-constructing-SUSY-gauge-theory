import D4Bridge.RowRepair
import XuGap.WilsonIdentity

/-! A row correction tested at any fixed angular input and pair of labels still has a finite expansion with decaying coefficients. -/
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
def rowInputAt (p : ModeInput d) (x y : SlotSpace m) : MomentRow V d m →ₗ[ℂ] V where
  toFun r := angularPolynomial r p x y
  map_add' r s := by
    simp only [angularPolynomial,LinearMap.sum_apply,LinearMap.smulRight_apply,
      Pi.add_apply,smul_add,Finset.sum_add_distrib,LinearMap.add_apply]
  map_smul' c r := by
    simp only [angularPolynomial,LinearMap.sum_apply,LinearMap.smulRight_apply,
      Pi.smul_apply,RingHom.id_apply]
    simp only [LinearMap.smul_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

theorem value_row (T : PolynomialRows V d m) (L : V →ₗ[ℂ] SlotSpace m)
    (v w : V) (p : ModeInput d) (t : ℝ) :
    (T.table.extend L).value v w p t = rowInputAt p (L v) (L w) (totalRow T t) := by
  rw [totalRow,map_sum]
  simp only [map_smul]
  rfl

variable {T' : PolynomialRows V d m}

theorem small_values (h : smallChange T T') (L : V →ₗ[ℂ] SlotSpace m)
    (v w : V) (p : ModeInput d) :
    (fun t => (T.table.extend L).value v w p t - (T'.table.extend L).value v w p t) ∈
      decayingSpan V := by
  simpa only [map_sub,value_row] using decaying_map h (rowInputAt p (L v) (L w))

#print axioms XuGap.NativeSchwartz.rowInputAt
#print axioms XuGap.NativeSchwartz.value_row
#print axioms XuGap.NativeSchwartz.small_values
end XuGap.NativeSchwartz
