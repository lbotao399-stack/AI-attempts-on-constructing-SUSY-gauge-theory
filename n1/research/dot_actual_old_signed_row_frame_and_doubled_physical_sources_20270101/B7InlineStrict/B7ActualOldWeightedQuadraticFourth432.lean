import B7ActualOldWeightedFourthJensen432
import Mathlib.Data.Fintype.BigOperators

namespace Step17Source.Occupied.Marked
open scoped BigOperators

theorem actualOldWeightedQuadraticFourth432 {I:Type*}[Fintype I]
    (b:ℝ)(d z:I→ℝ)(hb:0≤b)(hd:∀i,0≤d i):
    (b+∑i:I,d i*(z i)^2)^4≤
      (b+∑i:I,d i)^3*(b+∑i:I,d i*(z i)^8):=by
  let a:Option I→ℝ:=fun x=>x.elim b d
  let x:Option I→ℝ:=fun x=>x.elim 1 (fun i=>(z i)^2)
  have h:=actualOldWeightedFourthJensen432 (Finset.univ:Finset (Option I)) a x
    (fun i _=>by cases i <;> simp [a,hb,hd])
  simpa [a,x,Fintype.sum_option,←pow_mul] using h

end Step17Source.Occupied.Marked
