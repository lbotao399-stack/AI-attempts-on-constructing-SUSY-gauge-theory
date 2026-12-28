import XuGap.HookMetric
import XuGap.HookTrace

/-!
# Raised four-dimensional dual in signature +---

The lower orientation is positive on 0123. Raising all four
indices reverses it. The same table will be applied first to
vectors and then to their derivatives.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {V : Type*} [AddCommGroup V]


def raisedDual (D : Fin 4 → Fin 4 → V) : Fin 4 → Fin 4 → V :=
  ![![0,-D 2 3,-D 3 1,-D 1 2],
    ![D 2 3,0,-D 0 3,D 0 2],
    ![D 3 1,D 0 3,0,-D 0 1],
    ![D 1 2,-D 0 2,D 0 1,0]]

def axialThree (v : Fin 4 → V) : Fin 4 → Fin 4 → Fin 4 → V :=
  raisedDual (fun i j k => (if k = i then v j else 0) - (if k = j then v i else 0))

theorem raisedDual_swap (D : Fin 4 → Fin 4 → V) (i j : Fin 4) :
    raisedDual D i j = -raisedDual D j i := by
  fin_cases i <;> fin_cases j <;> simp [raisedDual]

theorem axialThree_last (v : Fin 4 → V) (i j k : Fin 4) :
    axialThree v i j k = -axialThree v i k j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [axialThree,raisedDual]

theorem axialThree_first (v : Fin 4 → V) (i j k : Fin 4) :
    axialThree v i j k = -axialThree v j i k :=
  congrFun (raisedDual_swap _ i j) k

theorem axialThree_exchange (v : Fin 4 → V) (i j k : Fin 4) :
    axialThree v i j k = -axialThree v k j i := by
  rw [axialThree_first v i j k,axialThree_last v j i k,axialThree_first v j k i,
    neg_neg]

#print axioms XuGap.raisedDual_swap
#print axioms XuGap.axialThree_last
#print axioms XuGap.axialThree_first
#print axioms XuGap.axialThree_exchange

end XuGap
