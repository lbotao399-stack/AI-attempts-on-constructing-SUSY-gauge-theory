import OddShell.AnomalyOrbit
import XuGap.PhysicalQuartic

/-! For both anomaly fields the defect of real covariance is annihilated by every mixed translation. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 1800000
set_option maxRecDepth 5400

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} (R : PointLorentz C B)

omit [MeasurableSpace Λ] in
theorem reverse_axial (F : PointMultiplet Z.fields.susy V τ) (d u : WeylPair) :
    F.axialState (u,d) = spinEval d (fun i => F.leftHook.j i u) := by
  rw [F.axial_eval]
  simp only [HookFrame.j,PointMultiplet.rightHook,PointMultiplet.leftHook,spinEval]
  module

omit [MeasurableSpace Λ] in
theorem anomaly_chiral (F : PointMultiplet Z.fields.susy V τ) (i : Fin 2) :
    F.bar i F.X = 0 ∧ F.Q i F.Xstar = 0 := by
  constructor
  · apply F.detects
    intro f t
    cases t <;> simp only [F.hbar,F.hX,Bool.not_false,Bool.not_true,if_true,
      Bool.false_eq_true,if_false,map_zero]
    rw [anomaly,map_add,map_smul,map_smul,FZ.dotted_scalar]
    simp only [Superalgebra.dotted,rotatedAction_one,smul_zero,add_zero]
  apply F.detects
  intro f t
  cases t <;> simp only [F.hQ,F.hStar,Bool.not_false,Bool.not_true,if_true,
    Bool.false_eq_true,if_false,map_zero]
  rw [anomaly,map_add,map_smul,map_smul,FZ.antichiral]
  simp only [Superalgebra.undotted,rotatedAction_one,smul_zero,add_zero]

include R in
theorem anomaly_stationary_pair (g : Λ) (i j : Fin 2) :
    F.deriv i j (R.act g F.X - F.X) = 0 ∧
      F.deriv i j (R.act g F.Xstar - F.Xstar) = 0 := by
  have hm : Function.Surjective (B.matrix g) := by
    intro x
    exact ⟨B.matrix g⁻¹ x, by
      change (B.matrix g * B.matrix g⁻¹) x = _
      rw [← map_mul,mul_inv_cancel,map_one]
      rfl⟩
  have hn : Function.Surjective (dottedMap (B.matrix g)) := by
    intro x
    have h := B.row_mul g g⁻¹ (0,x)
    rw [mul_inv_cancel,B.row_one] at h
    exact ⟨_,(congrArg Prod.snd h).symm⟩
  have hu : unitSpin (dottedMap (B.matrix g)) := by
    have h : unitSpin (B.matrix g) := B.proper g
    unfold unitSpin at *
    simpa [dottedMap_unit] using congrArg conj h
  constructor
  · refine hook_stationary F.leftHook (R.act g) _ _ hn hm (R.right g) (R.left g)
      (fun k => (anomaly_chiral F k).1) ?_ j i
    apply hook_anomaly_rotation F.leftHook (R.act g) _ _ hu (R.right g)
    intro x y
    rw [← reverse_axial,← reverse_axial,R.axial]
  refine hook_stationary F.rightHook (R.act g) _ _ hm hn (R.left g) (R.right g)
    (fun k => (anomaly_chiral F k).2) ?_ i j
  apply hook_anomaly_rotation F.rightHook (R.act g) _ _ (B.proper g) (R.left g)
  intro x y
  rw [← F.axial_eval,← F.axial_eval,R.axial]

#print axioms XuGap.NativeSchwartz.reverse_axial
#print axioms XuGap.NativeSchwartz.anomaly_chiral
#print axioms XuGap.NativeSchwartz.anomaly_stationary_pair
end XuGap.NativeSchwartz
