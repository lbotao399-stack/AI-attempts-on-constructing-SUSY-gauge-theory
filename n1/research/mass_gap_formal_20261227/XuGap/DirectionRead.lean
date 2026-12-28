import XuGap.PointColumns

/-!
# Reading the physical displacement in the inverse Pauli transform
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {G : Superalgebra D} {F : PointMultiplet G V τ}

/-- Evaluate a spinor matrix on an actual real four-vector. -/
def directionRead (w : Momentum) (A : SpinSlot → V) :=
  ∑ j, (w j : ℂ) • pauliRead j A

variable {W : Type} [AddCommGroup W] [Module ℂ W]

theorem directionRead_map (L : V →ₗ[ℂ] W) (w : Momentum) (A : SpinSlot → V) :
    L (directionRead w A) = directionRead w (fun i => L (A i)) := by
  simp only [directionRead,map_sum,map_smul,pauliRead_map]

theorem directionRead_sub (w : Momentum) (A B : SpinSlot → V) :
    directionRead w A - directionRead w B = directionRead w (fun i => A i - B i) := by
  unfold directionRead
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← smul_sub]
  congr 1
  unfold pauliRead
  split_ifs <;> module

theorem directionRead_zero (w : Momentum) :
    directionRead w (fun _ => (0 : V)) = 0 := by
  simp only [directionRead,pauliRead_zero,smul_zero,Finset.sum_const_zero]

theorem HookFrame.slot_p (R : HookFrame V) (i j : Fin 2) :
    R.p i (spinUnit j) = R.d i j :=
  spinColumn_unit (R.d i) j

theorem HookFrame.slot_j (R : HookFrame V) (i j : Fin 2) :
    R.j i (spinUnit j) = R.J i j :=
  spinColumn_unit (R.J i) j

theorem HookFrame.direction_read (R : HookFrame V) (u y : WeylPair) (v : V) :
    R.direction v u y = spinEval u (fun k => R.p k y v) := by
  simp only [HookFrame.direction,spinColumn,HookFrame.p,spinEval,LinearMap.coe_mk,
    AddHom.coe_mk,LinearMap.add_apply,LinearMap.smul_apply]

theorem PointMultiplet.oneForm_read (F : PointMultiplet G V τ) (w : Momentum) (y : WeylPair) :
    F.oneForm w y =
    directionRead w (fun j => F.polarA y j.1 (spinUnit j.2)) := by
  let L : V →ₗ[ℂ] V := (-1/(2*F.cX)) • F.rightHook.q y
  have e : F.oneForm w y = L (directionRead w (fun j => F.J j.1 j.2)) := by
    simp only [oneForm,spinColumn,LinearMap.coe_mk,AddHom.coe_mk,L,HookFrame.q,
      rightHook,spinEval,LinearMap.smul_apply,LinearMap.add_apply,directionRead]
    module
  rw [e,directionRead_map]
  simp only [polarA,HookFrame.slot_j]
  rfl

theorem PointMultiplet.ray_read (F : PointMultiplet G V τ) (u : WeylPair) :
    F.rayCurrent u = spinEval u (fun k => F.polarA (conj u) k (conj u)) := by
  have a : onRay F.rightHook.currentForm u =
      spinEval u (fun k => F.rightHook.q (conj u) (F.rightHook.j k (conj u))) := by
    simp only [onRay,HookFrame.currentForm,spinColumn,LinearMap.coe_mk,AddHom.coe_mk,
      spinEval,HookFrame.q,HookFrame.j,LinearMap.add_apply,LinearMap.smul_apply,
      map_add,map_smul]
    module
  rw [rayCurrent,a]
  unfold polarA spinEval
  module

#print axioms XuGap.directionRead_map
#print axioms XuGap.directionRead_sub
#print axioms XuGap.directionRead_zero
#print axioms XuGap.HookFrame.slot_p
#print axioms XuGap.HookFrame.slot_j
#print axioms XuGap.HookFrame.direction_read
#print axioms XuGap.PointMultiplet.oneForm_read
#print axioms XuGap.PointMultiplet.ray_read

end XuGap
