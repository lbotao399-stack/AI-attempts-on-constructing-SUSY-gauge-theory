import ActualOrdinaryAliasRootZero432
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FunProp

/-! Actual original literal centered box alias zero to all mixed
orders below the original convolution count. This is a receipt
for the true histBox and both analytic signs. It does not infer
a bound for a meromorphic nonprincipal factor without smoothness. -/
noncomputable section
open scoped BigOperators ContDiff
namespace Step17Source.Occupied.HardTwo

private theorem actualAllOrderPowerZero432 {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E→ℂ)
    (hf:ContDiff ℂ ∞ f)(x:E)(hx:f x=0)(m n:ℕ)(hn:n<m):
    iteratedFDeriv ℂ n (fun y=>f y^m) x=0:=by
  induction m generalizing n with
  | zero=>omega
  | succ m ih=>
    rw [show (fun y=>f y^(m+1))=(fun y=>f y^m*f y) by funext y; rw [pow_succ]]
    have h:=norm_iteratedFDeriv_mul_le (hf.pow m) hf x (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)
    have sumzero : (∑ i ∈ Finset.range (n+1),
      (n.choose i : ℝ)*‖iteratedFDeriv ℂ i (fun y=>f y^m) x‖*
        ‖iteratedFDeriv ℂ (n-i) f x‖)=0:=by
      apply Finset.sum_eq_zero
      intro i hi
      have hle:i≤n:=by simpa using Finset.mem_range.mp hi
      by_cases hip:i<m
      · rw [ih i hip,norm_zero,mul_zero,zero_mul]
      · have he:i=n:=by omega
        rw [he,Nat.sub_self, norm_iteratedFDeriv_zero, hx,norm_zero,mul_zero]
    rw [sumzero] at h
    exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))

theorem actualHistBoxAliasSmooth432 (step:ActualOrdinaryHistoryStep)
    (l:HistAlias step.L) :
    ContDiff ℂ ∞ (fun p:HistMomentum=>histBox step.L (histAliasMomentum step.L p l)) ∧
    ContDiff ℂ ∞ (fun p:HistMomentum=>histBox step.L (-(histAliasMomentum step.L p l))) := by
  unfold histBox histAliasMomentum
  constructor <;> apply contDiff_prod <;> intro i _
  · apply ContDiff.div_const
    apply ContDiff.sum
    intro j _
    fun_prop
  · apply ContDiff.div_const
    apply ContDiff.sum
    intro j _
    fun_prop

theorem actualNonprincipalBoxAllOrder432 (step:ActualOrdinaryHistoryStep)
    (l:HistAlias step.L)(hl:l≠histPrincipalAlias step.L step.hL)(m n:ℕ)(hn:n<m):
    iteratedFDeriv ℂ n (fun p:HistMomentum=>
      histBox step.L (histAliasMomentum step.L p l)^m) 0=0 ∧
    iteratedFDeriv ℂ n (fun p:HistMomentum=>
      histBox step.L (-(histAliasMomentum step.L p l))^m) 0=0 := by
  obtain ⟨ha,hb⟩:=actualHistBoxAliasSmooth432 step l
  obtain ⟨za,zb⟩:=actualNonprincipalBoxZero step l hl
  exact ⟨actualAllOrderPowerZero432 _ ha 0 za m n hn,
    actualAllOrderPowerZero432 _ hb 0 zb m n hn⟩

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistBoxAliasSmooth432
#print axioms Step17Source.Occupied.HardTwo.actualNonprincipalBoxAllOrder432
