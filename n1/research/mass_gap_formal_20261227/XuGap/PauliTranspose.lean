import XuGap.HookCartesian
import XuGap.HookTrace

/-!
# Independent inverse Pauli transforms commute
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {V : Type*} [AddCommGroup V] [Module ℂ V]


def pauliLinear (i : HookIdx) : (SpinSlot → V) →ₗ[ℂ] V where
  toFun := pauliRead i
  map_add' f g := by
    unfold pauliRead
    split_ifs <;> simp only [Pi.add_apply] <;> module
  map_smul' a f := by
    unfold pauliRead
    split_ifs <;> simp only [Pi.smul_apply,RingHom.id_apply] <;> module

theorem pauliRead_transpose (i j : HookIdx) (A : SpinSlot → SpinSlot → V) :
    pauliRead i (fun x => pauliRead j (A x)) =
      pauliRead j (fun y => pauliRead i (fun x => A x y)) := by
  have h (y : SpinSlot) : pauliRead i A y = pauliRead i (fun x => A x y) :=
    pauliRead_map (LinearMap.proj y) i A
  refine (pauliRead_map (pauliLinear j) i A).symm.trans ?_
  change pauliRead j (pauliRead i A) = _
  rw [show pauliRead i A = _ from funext h]

theorem pauliRead_scale (i : HookIdx) (c : ℂ) (A : SpinSlot → V) :
    pauliRead i (fun x => c • A x) = c • pauliRead i A :=
  map_smul (pauliLinear i) c A

theorem pauliRead_sub (i : HookIdx) (A B : SpinSlot → V) :
    pauliRead i (fun x => A x - B x) = pauliRead i A - pauliRead i B :=
  map_sub (pauliLinear i) A B

theorem pauliRead_factor (i : HookIdx) (A : SpinSlot → ℂ) (v : V) :
    pauliRead i (fun x => A x • v) = pauliRead i A • v :=
  (pauliRead_map ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight v) i A).symm

#print axioms XuGap.pauliRead_transpose
#print axioms XuGap.pauliRead_scale
#print axioms XuGap.pauliRead_sub
#print axioms XuGap.pauliRead_factor

end XuGap
