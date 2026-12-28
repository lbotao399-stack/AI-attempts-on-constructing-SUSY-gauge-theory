import XuGap.MotionSite
import XuGap.RotationSlot

/-!
# The flux fields in the same frame as the displacement
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {G : Superalgebra D} {F : PointMultiplet G V τ}

variable {y z : WeylPair} {B : V}

theorem HookFrame.adj_polar (R : HookFrame V) (t : WeylPair) :
    R.Q 1 (R.j 0 t) - R.Q 0 (R.j 1 t) = R.q t R.X := by
  simp only [HookFrame.j,HookFrame.q,spinEval,map_add,map_smul,LinearMap.add_apply,
    LinearMap.smul_apply]
  linear_combination (norm := module) t 0 • R.adj 0 + t 1 • R.adj 1

theorem HookFrame.polar_square (R : HookFrame V) (y z : WeylPair) (v : V) :
    R.q z (R.q y v) + R.q y (R.q z v) = 0 := by
  have a : R.q (y+z) = R.q y + R.q z := (spinColumn R.bar).map_add _ _
  have b := R.q_square (y+z) v
  simp only [a,LinearMap.add_apply,map_add,R.q_square,zero_add,add_zero] at b
  exact b

theorem PointMultiplet.axial_closed (F : PointMultiplet G V τ) (z : WeylPair) :
    F.rightHook.q z F.X = 0 := by
  have k (i : Fin 2) : F.bar i F.X = 0 := by
    apply F.detects
    intro t p
    cases p <;> simp only [F.hbar,F.hX,Bool.not_false,Bool.not_true,if_true,
      Bool.false_eq_true,if_false,map_zero]
    rw [anomaly,map_add,map_smul,map_smul,FZ.dotted_scalar]
    simp only [Superalgebra.dotted,rotatedAction_one,smul_zero,add_zero]
  simp only [HookFrame.q,PointMultiplet.rightHook,spinEval,LinearMap.add_apply,
    LinearMap.smul_apply,k,smul_zero,add_zero]

variable (a : SpecialCurl F y z B) (e : y 0 * z 1 - y 1 * z 0 = 1)
    (hc : F.cX ≠ 0)

include a hc in
theorem SpecialCurl.raw :
    F.rightHook.p 1 y (F.rightHook.q y (F.rightHook.j 0 y)) -
    F.rightHook.p 0 y (F.rightHook.q y (F.rightHook.j 1 y)) =
      F.rightHook.q z ((-2 * F.cX) • B) := by
  have r := congrArg (fun v : V => (-2 * F.cX) • v) a.eq
  have b : -2 * F.cX * (-1/(2*F.cX)) = 1 := by field_simp
  rw [map_smul]
  simpa only [PointMultiplet.polarA,map_smul,smul_sub,smul_smul,b,one_smul] using r

def SpecialCurl.fields (a : SpecialCurl F y z B)
    (e : y 0 * z 1 - y 1 * z 0 = 1) (hc : F.cX ≠ 0) : RotationFields V where
  Q := F.Q
  q := F.rightHook.q z
  q' := F.rightHook.q y
  p := fun i => F.rightHook.p i y
  d := fun i => F.rightHook.p i z
  j := fun i => F.rightHook.j i y
  l := fun i => F.rightHook.j i z
  X := F.X
  Xstar := F.Xstar
  B := (-2 * F.cX) • B
  QQ := F.fields.QQ
  qq' := F.rightHook.polar_square y z
  sq := F.rightHook.q_square y
  qQ := F.rightHook.polar_bracket z
  q'Q := F.rightHook.polar_bracket y
  Qp i k := F.undotted_commute y i k
  qp := F.polar_commute y z
  dQ i k v := (F.undotted_commute z k i v).symm
  chiral := F.axial_closed y
  anomaly i := by
    rw [← F.anomaly_eq,← neg_sub (F.rightHook.q y _),F.rightHook.oriented_trace e]
    simp only [PointMultiplet.rightHook,neg_sub]
  adj_j := F.rightHook.adj_polar y
  adj_l := F.rightHook.adj_polar z
  special := a.raw hc

#print axioms XuGap.HookFrame.adj_polar
#print axioms XuGap.HookFrame.polar_square
#print axioms XuGap.PointMultiplet.axial_closed
#print axioms XuGap.SpecialCurl.raw

end XuGap
