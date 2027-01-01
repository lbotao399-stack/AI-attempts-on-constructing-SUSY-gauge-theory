import ActualOrdinaryBareHistoryPole432

/-! Exact source split of the two alias declarations of ActualOrdinaryPositiveRowsSymbol432.
The full physical positive-row module should import this core instead of redeclaring them.
Only the same original centered alias and true momentum read are used. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators
/-- Centered ordinary alias reindex for momentum inversion.
On actual odd soft L, centered integer l ↦−l. Hard L=2 is a
separate translated alias bank, not this ordinary formula. -/
def actualOrdinaryNegativeAlias (step:ActualOrdinaryHistoryStep)(l:HistAlias step.L):
    HistAlias step.L:=
  fun μ=>⟨step.L-1-(l μ).val,by have h:= (l μ).isLt; omega⟩

/-- For actual odd soft L, reversed centered alias at −p is
literally −k_l, not another physical mode. -/
theorem actualOrdinaryNegativeAliasMomentum (step:ActualOrdinaryHistoryStep)
    (hodd:step.L%2=1)(p:HistMomentum)(l:HistAlias step.L):
    histAliasMomentum step.L (-p) (actualOrdinaryNegativeAlias step l)=
      -(histAliasMomentum step.L p l):=by
  funext i
  have hc: step.L-1-(l i).val+(l i).val=2*((step.L-1)/2):=by
    have hlt:=(l i).isLt
    omega
  have hc': ((step.L-1-(l i).val:ℕ):ℂ)+(l i).val=
       2*(((step.L-1)/2:ℕ):ℂ):=by exact_mod_cast hc
  have hl:(step.L:ℂ)≠0:=by exact_mod_cast step.hL.ne'
  simp only [histAliasMomentum,actualOrdinaryNegativeAlias,Pi.neg_apply]
  field_simp [hl]
  linear_combination (2*Real.pi:ℂ)*hc'

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryNegativeAliasMomentum
