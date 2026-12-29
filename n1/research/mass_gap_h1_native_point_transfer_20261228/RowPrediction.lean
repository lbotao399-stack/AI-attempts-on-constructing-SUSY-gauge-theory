import D4Bridge.RowValues
import D4Bridge.SampleMeasurements

/-! Push the algebraic row perturbation through the actual spherical prediction at each spectator. -/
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

def rowPrediction (f : V →ₗ[ℂ] ℂ) (x y : SlotSpace m) :
    MomentRow V d m →ₗ[ℂ] AngleTest where
  toFun r := ∑ a, f (r a x y) • indexedMonomial d a
  map_add' r s := by
    simp only [Pi.add_apply,LinearMap.add_apply,map_add,add_smul,Finset.sum_add_distrib]
  map_smul' c r := by
    simp only [Pi.smul_apply,LinearMap.smul_apply,map_smul,RingHom.id_apply,
      Finset.smul_sum,smul_eq_mul,smul_smul]

theorem row_prediction (T : PolynomialRows V d m) (L : V →ₗ[ℂ] SlotSpace m)
    (P₀ : Separated I V) (k : I) (v w : V) (t : ℝ) :
    (T.table.extend L).prediction (cartesianModes d) P₀ v w k t =
    rowPrediction (P₀.eval k) (L v) (L w) (totalRow T t) := by
  ext ω
  change (T.table.extend L).observed P₀ k v w t (sphereInput d ω) = _
  rw [WilsonTable.observe,value_row]
  change P₀.eval k (angularPolynomial (totalRow T t) (sphereInput d ω) (L v) (L w)) =
    (∑ a, P₀.eval k (totalRow T t a (L v) (L w)) • indexedMonomial d a : AngleTest) ω
  rw [angularPolynomial_read]
  simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,LinearMap.sum_apply,
    LinearMap.smul_apply,map_sum,map_smul,smul_eq_mul,mul_comm]

theorem prediction_change (h : smallChange T T') (L : V →ₗ[ℂ] SlotSpace m)
    (P₀ : Separated I V) (k : I) (v w : V) :
    (fun t => (T.table.extend L).prediction (cartesianModes d) P₀ v w k t -
      (T'.table.extend L).prediction (cartesianModes d) P₀ v w k t) ∈
      decayingSpan AngleTest := by
  simpa only [map_sub,row_prediction] using
    decaying_map h (rowPrediction (P₀.eval k) (L v) (L w))

#print axioms XuGap.NativeSchwartz.rowPrediction
#print axioms XuGap.NativeSchwartz.row_prediction
#print axioms XuGap.NativeSchwartz.prediction_change
end XuGap.NativeSchwartz
