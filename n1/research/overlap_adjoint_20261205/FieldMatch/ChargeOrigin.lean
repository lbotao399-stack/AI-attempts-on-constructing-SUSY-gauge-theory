import PointMatch
import LocalBounds.FinalFields
import XuGap.ChartActions

/-!
# The real supercharge on all smooth matrix elements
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
    {s : Sector J.resolution.smooth} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} (q : Charges g P.grade)
    {encode : Hook.S → τ} {e : ℝ}
    {p : Bool} {v : V}

def chargeField (F : PointMultiplet Z.fields.susy V τ) (z w : ℂ) (v : V) :=
  descentPhase⁻¹ • ((z • F.Q 0 v + w • F.Q 1 v) +
    (conj z • F.bar 0 v + conj w • F.bar 1 v))

theorem charge_parity (a : SingleParity F p v) (z w : ℂ) :
    SingleParity F (!p) (chargeField F z w v) :=
  (((a.Q 0).scale z |>.add ((a.Q 1).scale w)).add
    (((a.bar 0).scale (conj z)).add ((a.bar 1).scale (conj w)))).scale _

theorem read_charge (C : MultipletChart Z F) (p : Bool) (z w : ℂ)
    (f : SpaceTest) (v : V) :
    C.readTest (!p) f (chargeField F z w v) =
      gradedAction (D3.realCharge Z.fields.susy z w) p (C.readTest p f v) := by
  have dn : descentPhase ≠ 0 := Complex.exp_ne_zero _
  simp only [chargeField,map_smul,map_add,C.readQ,C.readBar,Superalgebra.undotted,
    Superalgebra.dotted,rotatedAction,LinearMap.smul_apply]
  rw [inv_smul_eq_iff₀ dn]
  cases p <;> simp only [D3.realCharge,gradedAction_even,gradedAction_odd,
    add_mul,mul_add,smul_mul_assoc,mul_smul_comm] <;> module

theorem parity_origin (C : MultipletChart Z F) (a : SingleParity F p v)
    (x y : J.resolution.smooth) :
    OriginValue (fun f => ⟪x,C.readTest p f v y⟫_ℂ) (C.point v x y) := by
  cases p
  · rw [C.even_entry a]
    exact C.part_value x y _ v
  rw [C.odd_entry a]
  exact C.part_value x y _ v

theorem charge_origin (C : MultipletChart Z F) (a : SingleParity F p v)
    (z w : ℂ) (x y : J.resolution.smooth) :
    C.point (chargeField F z w v) x y =
      C.point v (D3.realCharge Z.fields.susy z w x) y -
        Continuum.sign p * C.point v x (D3.realCharge Z.fields.susy z w y) := by
  apply (parity_origin C (charge_parity a z w) x y).eq
    ((parity_origin C a _ y).minus ((parity_origin C a x _).times (Continuum.sign p)))
  intro f _
  rw [read_charge]
  cases p <;> simp only [Continuum.sign,Bool.false_eq_true,if_true,if_false,
    gradedAction_even,gradedAction_odd,LinearMap.add_apply,LinearMap.sub_apply,
    Module.End.mul_apply,inner_sub_right,inner_add_right,one_mul,
    neg_one_mul,sub_neg_eq_add] <;> rw [D3.charge_sym Z.fields.susy z w x]

#print axioms XuGap.EnergyUnits.charge_parity
#print axioms XuGap.EnergyUnits.read_charge
#print axioms XuGap.EnergyUnits.parity_origin
#print axioms XuGap.EnergyUnits.charge_origin
end EnergyUnits
end XuGap
