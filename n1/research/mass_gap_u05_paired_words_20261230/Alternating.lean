import PairedWords.Brackets

/-! An alternating three-color product, with all repeated colors removed. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable {f : Fin 3 → A} (h : ∀ i j, ac (f i) (f j) = 0)

def wedge (f : Fin 3 → A) (i j k : Fin 3) := f i * f j * f k

include h

omit [NormedAlgebra ℂ A] in
theorem swap_first (i j k : Fin 3) : wedge f i j k = -wedge f j i k := by
  have e : f i * f j = -(f j * f i) := eq_neg_of_add_eq_zero_left (h i j)
  rw [wedge,wedge,e,neg_mul]

omit [NormedAlgebra ℂ A] in
theorem swap_last (i j k : Fin 3) : wedge f i j k = -wedge f i k j := by
  have e : f j * f k = -(f k * f j) := eq_neg_of_add_eq_zero_left (h j k)
  rw [wedge,wedge,mul_assoc,e,mul_neg,mul_assoc]

theorem repeated (i : Fin 3) : f i * f i = 0 := by
  have e : f i * f i + f i * f i = 0 := h i i
  calc
    _ = (1 / 2 : ℂ) • (f i * f i + f i * f i) := by module
    _ = 0 := by rw [e,smul_zero]

theorem first_zero (i j : Fin 3) : wedge f i i j = 0 := by
  rw [wedge,repeated h,zero_mul]

theorem last_zero (i j : Fin 3) : wedge f i j j = 0 := by
  rw [wedge,mul_assoc,repeated h,mul_zero]

theorem outside_zero (i j : Fin 3) : wedge f i j i = 0 := by
  rw [swap_last h,first_zero h,neg_zero]

#print axioms PairedWords.wedge
#print axioms PairedWords.swap_first
#print axioms PairedWords.swap_last
#print axioms PairedWords.repeated
#print axioms PairedWords.first_zero
#print axioms PairedWords.last_zero
#print axioms PairedWords.outside_zero

end PairedWords
end
