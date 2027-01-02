import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators
theorem rawTopNativeRealTsumFiniteAction432 {S T:Type}[Fintype S]
    (f:T→S→ℝ)(b:S→ℝ)(h:∀q:S,Summable (fun z=>f z q*b q)):
    (∑q:S,(∑'z:T,f z q)*b q)=∑'z:T,∑q:S,f z q*b q:=by
  calc
    _=∑q:S,∑'z:T,f z q*b q:=Finset.sum_congr rfl (fun q _=>tsum_mul_right.symm)
    _=_:=(Summable.tsum_finsetSum (fun q _=>h q)).symm

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeRealTsumFiniteAction432
