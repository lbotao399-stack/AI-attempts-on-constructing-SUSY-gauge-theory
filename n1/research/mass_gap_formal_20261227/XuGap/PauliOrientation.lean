import XuGap.RaisedDual
import XuGap.PauliExterior

/-!
# The Hodge transform with the first two indices raised
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {V : Type*} [AddCommGroup V] [Module ℂ V]


theorem raisedDual_table (A D : Fin 4 → Fin 4 → V)
    (s : ∀ i j, A i j = -A j i) (z : ∀ i, A i i = 0)
    (h : A 0 1 = D 2 3 ∧ A 0 2 = D 3 1 ∧ A 0 3 = D 1 2 ∧
       A 2 3 = -D 0 1 ∧ A 3 1 = -D 0 2 ∧ A 1 2 = -D 0 3) (i j : Fin 4) :
    ((hookSign i * hookSign j : ℝ) : ℂ) • A i j = raisedDual D i j := by
  obtain ⟨a,b,c,d,e,g⟩ := h
  fin_cases i <;> fin_cases j <;>
    simp [raisedDual,hookSign,z,s 1 0,s 2 0,s 3 0,s 3 2,s 1 3,s 2 1,a,b,c,d,e,g]

theorem raisedDual_star (D : SpinSlot → SpinSlot → V) (i j : Fin 4) :
    ((hookSign i * hookSign j : ℝ) : ℂ) • readTwo (starTwo (exteriorTwo D)) i j =
      raisedDual (readTwo (exteriorTwo D)) i j :=
  raisedDual_table _ _ (starTwo_skew D) (starTwo_diagonal D) (starTwo_components D) i j

#print axioms XuGap.raisedDual_table
#print axioms XuGap.raisedDual_star

end XuGap
