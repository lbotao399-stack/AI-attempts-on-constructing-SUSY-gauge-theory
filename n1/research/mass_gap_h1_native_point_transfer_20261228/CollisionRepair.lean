import D4Bridge.RowValues

/-! The chosen finite part and the original primitive are unchanged by a decreasing row perturbation. -/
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

theorem collision_eval (T : PolynomialRows V d m) (L : V →ₗ[ℂ] SlotSpace m) (s : V)
    (c : FinitePart) (f : V →ₗ[ℂ] ℂ) :
    f ((T.table.extend L).collision c s) =
      c.value (fun t => f ((T.table.extend L).value s s (1,0) t)) := by
  let O := T.table.extend L
  have e : (fun t => f (O.value s s (1,0) t)) =
      ∑ j, f (O.op j (1,0) s s) • O.c j := by
    funext t
    simp only [WilsonTable.value,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,mul_comm]
  change f (O.collision c s) = c.value (fun t => f (O.value s s (1,0) t))
  rw [e]
  simp only [WilsonTable.collision,map_sum,map_smul,smul_eq_mul,mul_comm]

theorem collision_same (h : smallChange T T') (L : V →ₗ[ℂ] SlotSpace m)
    (c : FinitePart) (s : V) :
    (T.table.extend L).collision c s = (T'.table.extend L).collision c s := by
  apply output_ext
  intro f
  rw [collision_eval,collision_eval,← sub_eq_zero,← map_sub]
  apply c.limit
  simpa only [map_sub] using decaying_zero
    (decaying_map (small_values h L s s (1,0)) f)

def identity_after_repair (h : smallChange T T')
    (X : WilsonIdentity R (T.table.extend L) c s l) :
    WilsonIdentity R (T'.table.extend L) c s l where
  source := X.source
  scalar := X.scalar
  unit := X.unit
  Y := X.Y
  relation := by rw [← collision_same h]; exact X.relation
  nonzero := X.nonzero

#print axioms XuGap.NativeSchwartz.collision_eval
#print axioms XuGap.NativeSchwartz.collision_same
#print axioms XuGap.NativeSchwartz.identity_after_repair
end XuGap.NativeSchwartz
