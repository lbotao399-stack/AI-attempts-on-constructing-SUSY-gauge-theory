import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

/-! Uncut square minus actual cut square with ordered pair labels.
At least one omitted pair is counted once even if both omitted.
A finite truncation T must retain the actual finite cut S;
the complete absolutely convergent continuation is then exact. -/
noncomputable section
namespace ActualFirstEllPairReentryCore432
open scoped BigOperators
variable {I:Type}[DecidableEq I]

theorem actualEllOrderedTailFinite432 (T S:Finset I)(hSub:S⊆T)(a:I→ℝ):
    (∑i∈T,a i)^2-(∑i∈S,a i)^2=
      ∑q∈(T×ˢT).filter (fun q=>q.1∉S∨q.2∉S),a q.1*a q.2:=by
  classical
  have hprod:S×ˢS⊆T×ˢT:=by
    intro q hq
    exact Finset.mem_product.mpr ⟨hSub (Finset.mem_product.mp hq).1,
      hSub (Finset.mem_product.mp hq).2⟩
  have hfilter:(T×ˢT).filter (fun q=>q.1∉S∨q.2∉S)=
      (T×ˢT) \ (S×ˢS):=by ext q;simp [not_and_or]
  rw [hfilter]
  have hsplit:=Finset.sum_sdiff hprod (f:=fun q:I×I=>a q.1*a q.2)
  have hT:(∑q∈T×ˢT,a q.1*a q.2)=(∑i∈T,a i)^2:=by
    rw [Finset.sum_product]
    simp_rw [←Finset.mul_sum]
    rw [←Finset.sum_mul,pow_two]
  have hS:(∑q∈S×ˢS,a q.1*a q.2)=(∑i∈S,a i)^2:=by
    rw [Finset.sum_product]
    simp_rw [←Finset.mul_sum]
    rw [←Finset.sum_mul,pow_two]
  linarith only [hT,hS,hsplit]

theorem actualEllOrderedPairAbsolute432 (a:I→ℝ)(ha:Summable (fun i=>|a i|)):
    Summable (fun q:I×I=>|a q.1*a q.2|):=by
  simp only [abs_mul]
  apply (summable_prod_of_nonneg (fun q:I×I=>mul_nonneg (abs_nonneg _) (abs_nonneg _))).2
  constructor
  · intro i
    exact ha.mul_left _
  · simp_rw [tsum_mul_left]
    exact ha.mul_right _

theorem actualEllOrderedTailAbsolute432 (S:Finset I)(a:I→ℝ)
    (ha:Summable (fun i=>|a i|)):
    Summable (fun q:I×I=>if q.1∉S∨q.2∉S then |a q.1*a q.2| else 0):=by
  apply Summable.of_nonneg_of_le _ _ (actualEllOrderedPairAbsolute432 a ha)
  · intro q;split_ifs <;> positivity
  · intro q;split_ifs <;> simp

end ActualFirstEllPairReentryCore432
#print axioms ActualFirstEllPairReentryCore432.actualEllOrderedTailFinite432
#print axioms ActualFirstEllPairReentryCore432.actualEllOrderedTailAbsolute432
