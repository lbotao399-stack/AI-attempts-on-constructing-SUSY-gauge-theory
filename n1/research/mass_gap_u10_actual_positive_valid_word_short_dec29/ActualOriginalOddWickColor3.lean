import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
namespace XuGap
set_option maxHeartbeats 1000000
/-- Exact SU(2) adjoint three color count for four F12·X slots with
ordered Maxwell and Majorana pair matchings. Neither color-loop
coefficient is asserted for interacting covariance. -/
def oddWickMatch3 (i:Fin 3) (c:Fin 4→Fin 3):Bool:=
  if i=0 then decide (c 0=c 1∧c 2=c 3)
  else if i=1 then decide (c 0=c 2∧c 1=c 3)
  else decide (c 0=c 3∧c 1=c 2)
def oddWickColor3 (i j:Fin 3):ℕ:=
  (Finset.univ.filter fun c:Fin 4→Fin 3=>oddWickMatch3 i c&&oddWickMatch3 j c).card
theorem oddWickColor3_count (i j:Fin 3):
    oddWickColor3 i j=if i=j then 9 else 3:=by
  fin_cases i <;> fin_cases j <;> decide
#print axioms oddWickColor3_count
end XuGap
