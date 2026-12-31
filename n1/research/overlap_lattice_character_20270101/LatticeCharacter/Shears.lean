import LatticeCharacter.Orbit

/-! The two elementary subgroups with arbitrary complex slopes. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib LatticeGap
open scoped ComplexConjugate Matrix
namespace LatticeCharacter

def shear (upper : Bool) (u : ℂ) : SL2 := if upper then Sl2.up u else Sl2.lo u

theorem shear_zero (b : Bool) : shear b 0 = 1 := by
  cases b <;> simp [shear,Sl2.up_zero,Sl2.lo_zero]

theorem shear_add (b : Bool) (z w : ℂ) : shear b (z + w) = shear b z * shear b w := by
  ext i j
  cases b <;> fin_cases i <;> fin_cases j <;>
    simp [shear,Sl2.up,Sl2.lo,Matrix.mul_apply,Fin.sum_univ_two,add_comm]

theorem shear_neg (b : Bool) (z : ℂ) : shear b (-z) = (shear b z)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← shear_add,neg_add_cancel,shear_zero])

theorem shear_star (b : Bool) (z : ℂ) :
    Matrix.SpecialLinearGroup.map (starRingEnd ℂ) (shear b z) = shear b (conj z) := by
  ext i j
  change conj ((shear b z).1 i j) = _
  cases b <;> fin_cases i <;> fin_cases j <;> simp [shear,Sl2.up,Sl2.lo]

theorem shear_entries (b : Bool) (w : ℂ) : Entries (fun z => shear b (z * w)) := by
  have h (a : ℂ) : (fun _ : ℂ => a) ∈ Submodule.span ℂ (range powerLine) := by
    simpa using affine_mem a 0
  have g : (fun z : ℂ => z * w) ∈ Submodule.span ℂ (range powerLine) := by
    simpa using affine_mem 0 w
  intro i j
  cases b <;> fin_cases i <;> fin_cases j <;> first | exact g | exact h 0 | exact h 1

end LatticeCharacter

#print axioms LatticeCharacter.shear_zero
#print axioms LatticeCharacter.shear_add
#print axioms LatticeCharacter.shear_neg
#print axioms LatticeCharacter.shear_star
#print axioms LatticeCharacter.shear_entries
