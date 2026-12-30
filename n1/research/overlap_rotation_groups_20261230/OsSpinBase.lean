import GoT.Defs

/-!
# The spatial spin subgroup and its central full turn
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection


def rotations : Subgroup SL2 where
  carrier := {A | A.val ∈ unitary M2}
  one_mem' := (unitary M2).one_mem
  mul_mem' := by
    intro A B a b
    exact (unitary M2).mul_mem a b
  inv_mem' := by
    intro A a
    have b : (A⁻¹ : SL2).val * A.val = 1 :=
      congrArg Subtype.val (inv_mul_cancel A)
    have j : A.val * star A.val = 1 := a.2
    have y : (A⁻¹ : SL2).val = star A.val := by
      calc
        _ = (A⁻¹ : SL2).val * (A.val * star A.val) := by rw [j,mul_one]
        _ = star A.val := by rw [← mul_assoc,b,one_mul]
    change (A⁻¹ : SL2).val ∈ unitary M2
    rw [y]
    exact ⟨by rw [star_star,j],by rw [star_star];exact a.1⟩

def fullTurn : rotations :=
  ⟨⟨(-1 : M2),by simp [Matrix.det_fin_two]⟩,by
    change (-1 : M2) ∈ unitary M2
    constructor <;> simp⟩

#print axioms OsReflection.rotations
#print axioms OsReflection.fullTurn
end OsReflection
