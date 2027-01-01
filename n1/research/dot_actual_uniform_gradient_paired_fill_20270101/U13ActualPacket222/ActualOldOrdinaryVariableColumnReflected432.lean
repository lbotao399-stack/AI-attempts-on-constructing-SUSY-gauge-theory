import ActualOldOrdinaryVariableColumnAliasExact432
import ActualOldOrdinaryCenteredBoxReflection432
/-! True variable box reflected transpose at -p. Its alias coefficient
equals the same t_l(p) by actual odd alias reflection and centered
h_L evenness; no conjugation imposed on complex strip. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryVariableColumnReflected432(L m:ℕ)(hL:0<L)(hodd:L%2=1)[NeZero L]
    (p:HistMomentum)(l:HistAlias L):
    (∑r:HistAlias L,actualAliasPhysicalPhase432 L p l r*
      actualOldOrdinaryVariableColumnLiteral432 L m (-p) r)/(L:ℂ)^2=
      ((Real.sqrt (L:ℝ):ℝ):ℂ)⁻¹*histBox L (histAliasMomentum L p l)^m:=by
  have h:=actualOldOrdinaryVariableColumnAliasExact432 L m hL (-p)
    (actualOldOrdinaryAliasReflect432 L l)
  rw [actualOldOrdinaryAliasBoxReflection432 L hL hodd p l] at h
  have he(r:HistAlias L):(actualAliasPhysicalPhase432 L (-p) (actualOldOrdinaryAliasReflect432 L l) r)⁻¹=
      actualAliasPhysicalPhase432 L p l r:=by
    unfold actualAliasPhysicalPhase432
    simp_rw [actualOldOrdinaryAliasReflectMomentum432 L hL hodd p l,neg_mul,Finset.sum_neg_distrib,mul_neg]
    rw [Complex.exp_neg,inv_inv]
  simp_rw [he] at h
  exact h
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryVariableColumnReflected432
