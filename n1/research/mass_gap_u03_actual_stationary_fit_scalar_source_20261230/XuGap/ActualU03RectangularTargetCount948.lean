import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-! Actual original compressed transfer target is F_+⊕G_-.
Spin grading has two complex spin coordinates times adjoint color3,
at each true fine and coarse site. No coarse-only 12V substitution. -/
namespace XuGap.ActualU03RectangularTargetCount948

theorem rectangular_target_count {F G:Type*}[Fintype F][Fintype G]
    (L V:ℕ)(hF:Fintype.card F=L^4*V)(hG:Fintype.card G=V):
    Fintype.card ((F×Fin 6)⊕(G×Fin 6))=6*(L^4+1)*V:=by
  simp [Fintype.card_sum,Fintype.card_prod,hF,hG]
  ring

end XuGap.ActualU03RectangularTargetCount948
#print axioms XuGap.ActualU03RectangularTargetCount948.rectangular_target_count
