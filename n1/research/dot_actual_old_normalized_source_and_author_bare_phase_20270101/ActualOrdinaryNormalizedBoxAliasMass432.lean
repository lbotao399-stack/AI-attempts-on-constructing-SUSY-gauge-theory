import ActualOrdinaryPhysicalAliasOrthogonality432
import ActualHardTwoDiagonalHistorySymbol432

/-! Actual normalized ordinary centered box squared alias mass.
The negative momentum factor is the analytic opposite, so
the exact mass identity holds already before real restriction.
This uses the genuine finite alias phase root orthogonality. -/
namespace Step17Source.Occupied.HardTwo
noncomputable section
open scoped BigOperators

def actualOrdinaryAxisAlias432 (L:ℕ)(p:ℂ)(a:Fin L):ℂ :=
  (p+(2*Real.pi:ℂ)*((a.val:ℂ)-(((L-1)/2:ℕ):ℂ)))/(L:ℂ)

def actualOrdinaryAxisBox432 (L:ℕ)(k:ℂ):ℂ :=
  (∑r:Fin L,Complex.exp (Complex.I*((r.val:ℂ)-(((L-1)/2:ℕ):ℂ))*k))/(L:ℂ)

theorem actualOrdinaryAxisAliasMassKernel432 (L:ℕ)(hL:0<L)
    (p:ℂ)(r s:Fin L) :
    (∑a:Fin L,Complex.exp (Complex.I*actualOrdinaryAxisAlias432 L p a*
      ((r.val:ℂ)-(s.val:ℂ)))) =
      if r=s then (L:ℂ) else 0 := by
  have hLc:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
  have he (a:Fin L):
      Complex.exp (Complex.I*actualOrdinaryAxisAlias432 L p a*
        ((r.val:ℂ)-(s.val:ℂ))) =
        Complex.exp (Complex.I*p*((r.val:ℂ)-(s.val:ℂ))/(L:ℂ)) *
          actualAliasSlotPhase432 L r s a := by
    unfold actualOrdinaryAxisAlias432 actualAliasSlotPhase432
    rw [←Complex.exp_add]
    congr 1
    field_simp [hLc]
    ring
  simp_rw [he,←Finset.mul_sum,actualAliasSlotPhaseSum432 L hL]
  by_cases h:r=s
  · subst s
    simp
  · simp [h]

theorem actualOrdinaryAxisBoxPairExpand432 (L:ℕ)(hL:0<L)(k:ℂ):
    actualOrdinaryAxisBox432 L k*actualOrdinaryAxisBox432 L (-k)=
      (∑r:Fin L,∑s:Fin L,Complex.exp (Complex.I*k*((r.val:ℂ)-(s.val:ℂ))))/
        (L:ℂ)^2 := by
  have hLc:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
  unfold actualOrdinaryAxisBox432
  rw [div_mul_div_comm,←pow_two,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [←Complex.exp_add]
  congr 1
  ring

theorem actualOrdinaryAxisBoxAliasMass432 (L:ℕ)(hL:0<L)(p:ℂ):
    (∑a:Fin L,actualOrdinaryAxisBox432 L (actualOrdinaryAxisAlias432 L p a)*
      actualOrdinaryAxisBox432 L (-actualOrdinaryAxisAlias432 L p a))=1:=by
  classical
  have hLc:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
  simp_rw [actualOrdinaryAxisBoxPairExpand432 L hL]
  rw [←Finset.sum_div,Finset.sum_comm]
  conv_lhs =>
    congr 1
    congr
    ext r
    rw [Finset.sum_comm]
  simp_rw [actualOrdinaryAxisAliasMassKernel432 L hL]
  simp [hLc]
  field_simp [hLc]

theorem actualOrdinaryBoxAliasMass432 (L:ℕ)(hL:0<L)(p:HistMomentum):
    (∑a:HistAlias L,
      histBox L (histAliasMomentum L p a)*
      histBox L (-histAliasMomentum L p a))=1:=by
  classical
  unfold histBox
  simp_rw [←Finset.prod_mul_distrib]
  rw [←Fintype.piFinset_univ,Finset.sum_prod_piFinset]
  have h (i:Fin 4) (a:Fin L) :
      histAliasMomentum L p (fun _=>a) i=actualOrdinaryAxisAlias432 L (p i) a :=rfl
  change (∏i:Fin 4,∑a:Fin L,
    actualOrdinaryAxisBox432 L (actualOrdinaryAxisAlias432 L (p i) a)*
      actualOrdinaryAxisBox432 L (-actualOrdinaryAxisAlias432 L (p i) a))=1
  simp_rw [actualOrdinaryAxisBoxAliasMass432 L hL]
  simp

end
end Step17Source.Occupied.HardTwo
