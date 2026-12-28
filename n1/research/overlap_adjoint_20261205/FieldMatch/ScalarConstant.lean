import ScalarAverage
import XuGap.WeightVacuum
import XuGap.ChartActions
import XuGap.CollisionDescent

/-!
# The vacuum row of the scalar collision

Identify the unit and a single dotted variation on the actual fields.
No chiral root or vanishing of an abstract vacuum functional is assumed.
-/
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges hookTests)

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z : ContinuumSector J L ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

    {φ one : V}

theorem vacuum_dotted (C : MultipletChart Z F) (i : Fin 2) (v : V) :
    C.point (F.bar i v) Z.fields.vacuum Z.fields.vacuum = 0 := by
  have a (p : Bool) :
      (Z.fields.form (C.label (!p) (F.bar i v))).read 0 Z.fields.vacuum Z.fields.vacuum = 0 := by
    apply (C.part_value _ _ (!p) (F.bar i v)).eq OriginValue.empty
    intro g _
    rw [C.readBar]
    cases p <;> simp only [Superalgebra.dotted,rotatedAction,LinearMap.smul_apply,
      gradedAction_even,gradedAction_odd,LinearMap.add_apply,LinearMap.sub_apply,
      Module.End.mul_apply,inner_smul_right,inner_add_right,inner_sub_right,
      ← Z.fields.susy.adj,(Z.vacuum_susy i).1,(Z.vacuum_susy i).2,map_zero,
      inner_zero_right,inner_zero_left,add_zero,sub_zero,mul_zero]
  exact (congrArg₂ (· + ·) (a true) (a false)).trans (add_zero _)

theorem vacuum_descendant (C : MultipletChart Z F) (z : WeylPair) (v : V) :
    C.point (F.rightHook.q z v) Z.fields.vacuum Z.fields.vacuum = 0 := by
  simp only [HookFrame.q,PointMultiplet.rightHook,spinEval,LinearMap.add_apply,
    LinearMap.smul_apply,C.point_add,C.point_scale,vacuum_dotted,mul_zero,add_zero]

theorem unit_mean (k : ScalarIdentity F one) (hn : C.normalizedUnit one) :
    C.point one Z.fields.vacuum Z.fields.vacuum = 1 := by
  rw [C.unit_entry k hn,inner_self_eq_norm_sq_to_K]
  change (↑‖(Z.fields.vacuum : H)‖ : ℂ)^2 = 1
  simp [Z.fields.normalized]

variable {I Y : Type} [AddCommGroup Y] [Module ℂ Y] {P : Separated I Y}
    {fp : FinitePart} {S : DottedSpin Y UniformGradient.Z} {ξ : ℂ}

theorem scalar_constant (k : ScalarIdentity F one) (hn : C.normalizedUnit one)
    (Φ : AngularWord P Unit) (j : I) (embed : Y →ₗ[ℂ] V)
    (ev : ∀ y, P.eval j y = C.point (embed y) Z.fields.vacuum Z.fields.vacuum)
    (z : WeylPair) (v e : Y) (ident : embed e = one)
    (charge : embed (S.q v) = F.rightHook.q z (embed v))
    (eq : Φ.part fp () - ξ • e = S.q v) :
    fp.value (Φ.test () j) = ξ := by
  have h := congrArg (P.eval j) eq
  rw [map_sub,map_smul,ev e,ident,unit_mean k hn,smul_eq_mul,mul_one,ev (S.q v),
    charge,vacuum_descendant,sub_eq_zero] at h
  rw [Φ.test_part,h]

#print axioms XuGap.EnergyUnits.vacuum_dotted
#print axioms XuGap.EnergyUnits.vacuum_descendant
#print axioms XuGap.EnergyUnits.unit_mean
#print axioms XuGap.EnergyUnits.scalar_constant
end EnergyUnits
end XuGap
