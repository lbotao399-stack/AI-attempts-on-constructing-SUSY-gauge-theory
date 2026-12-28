import XuGap.PauliTranspose

/-!
# Permuting lower indices commutes with reconstruction
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {V : Type*} [AddCommGroup V] [Module ℂ V]


def swapFirst (D : Tensor3 V) : Tensor3 V := fun x y z => D y x z

def hookCycle (D : Tensor3 V) : Tensor3 V := fun x y z => D y z x

theorem pauliRead_sum (i : HookIdx) (v w : SpinSlot → V) :
    pauliRead i (fun x => v x + w x) = pauliRead i v + pauliRead i w :=
  map_add (pauliLinear i) v w

def cartesianLinear (i j k : HookIdx) : Tensor3 V →ₗ[ℂ] V where
  toFun D := cartesian D i j k
  map_add' D E := by
    have h (x y : SpinSlot) : pauliRead k (D x y + E x y) =
        pauliRead k (D x y) + pauliRead k (E x y) := map_add (pauliLinear k) _ _
    simp only [cartesian,Pi.add_apply,h,pauliRead_sum]
  map_smul' c D := by
    have h (x y : SpinSlot) : pauliRead k (c • D x y) =
        c • pauliRead k (D x y) := map_smul (pauliLinear k) _ _
    simp only [cartesian,Pi.smul_apply,h,pauliRead_scale,RingHom.id_apply]

theorem cartesian_swap (D : Tensor3 V) (i j k : HookIdx) :
    cartesian (swapFirst D) i j k = cartesian D j i k := by
  exact pauliRead_transpose i j (fun x y => pauliRead k (D y x))

theorem cartesian_cycle (D : Tensor3 V) (i j k : HookIdx) :
    cartesian (hookCycle D) i j k = cartesian D j k i := by
  rw [cartesian,pauliRead_transpose,cartesian]
  apply congrArg (pauliRead j)
  funext y
  exact pauliRead_transpose i k (fun x z => D y z x)

theorem cartesian_sub (D E : Tensor3 V) (i j k : HookIdx) :
    cartesian (D-E) i j k = cartesian D i j k - cartesian E i j k :=
  map_sub (cartesianLinear i j k) D E

#print axioms XuGap.pauliRead_sum
#print axioms XuGap.cartesian_swap
#print axioms XuGap.cartesian_cycle
#print axioms XuGap.cartesian_sub

end XuGap
