import CommonRing.EmptyShell
import CommonRing.ScalarReference

/-! The variation disappears in the same vacuum. No choice of the sign of its one-point function is made. -/
noncomputable section
open Filter Topology Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 2200000

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F} {s one : V} (sc : PointScalar F s)
    (un : ScalarIdentity F one) (hn : C.normalizedUnit one)
    [MeasurableSpace Λ]
local notation "Ω" => Z.fields.vacuum
attribute [local instance] AngularReference.norm AngularReference.inner AngularReference.dim AngularReference.finite

include un hn in
omit [MeasurableSpace Λ] in
theorem vacuum_unit : C.mean one = 1 := by
  change C.point one Ω Ω = _
  rw [C.unit_entry un hn,inner_self_eq_norm_sq_to_K]
  change (↑‖(Ω:H)‖ : ℂ)^2 = 1
  simp [Z.fields.normalized]

variable (a : ScalarReference C s)
    (shell : EmptyShell C a.angle.sep a.angle.L s)
    (c : FinitePart) {ξ : ℂ} (w : V)
    (relation : a.angle.O.collision c s - ξ • one = F.rightHook.q (spinUnit 1) w)

include sc un hn shell relation in
theorem observed_square : (C.mean s)^2 = ξ := by
  have h := congrArg C.mean relation
  have eq : F.rightHook.q (spinUnit 1) = F.bar 1 := spinColumn_unit F.bar 1
  rw [eq,map_sub,map_smul,smul_eq_mul,vacuum_unit un hn,mul_one,vacuum_bar C,
    collision_mean sc shell a.angle.ordered.scalar c] at h
  exact sub_eq_zero.mp h

#print axioms XuGap.NativeSchwartz.vacuum_unit
#print axioms XuGap.NativeSchwartz.observed_square
end XuGap.NativeSchwartz
