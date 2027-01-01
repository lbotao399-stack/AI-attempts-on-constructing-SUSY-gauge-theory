import ActualOrdinaryPhysicalAliasOrthogonality432
import OriginalActualPhysicalFlatCellCore851

/-! Actual cell alias Parseval for the physical mixed M_f bank.
The inner finite sum is exactly L^4 times the independent alias
Gram; the outer physical parent count appears separately. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualPhysicalFlatSymbolEntry851
noncomputable section
open scoped BigOperators Matrix

theorem actualOldAliasPhaseRealConj432 (L:ℕ)(hL:0<L)(p:Momentum)
    (l r:HistAlias L):
    star (actualAliasPhysicalPhase432 L (fun i=>(p i:ℂ)) l r)=
      (actualAliasPhysicalPhase432 L (fun i=>(p i:ℂ)) l r)⁻¹:=by
  unfold actualAliasPhysicalPhase432
  rw [Complex.star_def,←Complex.exp_conj,←Complex.exp_neg]
  congr 1
  simp [histAliasMomentum,Complex.conj_ofReal,Complex.conj_I]
  have htwo:(starRingEnd ℂ) (2:ℂ)=2:=map_ofNat _ _
  rw [htwo]

theorem actualOldAliasCellGram432 (L:ℕ)(hL:0<L)(p:Momentum)
    (f g:HistAlias L→ℂ):
    (∑r:HistAlias L,star (∑l:HistAlias L,
      actualAliasPhysicalPhase432 L (fun i=>(p i:ℂ)) l r*f l)*
      (∑l:HistAlias L,actualAliasPhysicalPhase432 L (fun i=>(p i:ℂ)) l r*g l))=
      (L:ℂ)^4*(∑l:HistAlias L,star (f l)*g l):=by
  classical
  simp only [star_sum,star_mul]
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  have horth (a b:HistAlias L):
      (∑r:HistAlias L,star (actualAliasPhysicalPhase432 L (fun i=>(p i:ℂ)) a r)*
        actualAliasPhysicalPhase432 L (fun i=>(p i:ℂ)) b r)=
        if a=b then (L:ℂ)^4 else 0:=by
    calc
      _=∑r:HistAlias L,actualAliasPhysicalPhase432 L (fun i=>(p i:ℂ)) b r*
        (actualAliasPhysicalPhase432 L (fun i=>(p i:ℂ)) a r)⁻¹:=by
        apply Finset.sum_congr rfl
        intro r _
        rw [actualOldAliasPhaseRealConj432 L hL p,mul_comm]
      _=_:=by
        simpa only [eq_comm] using actualAliasPhysicalOrthogonality432 L hL
          (fun i=>(p i:ℂ)) b a
  calc
    _=∑a:HistAlias L,∑b:HistAlias L,
      (star (f a)*g b)*(∑r:HistAlias L,
        star (actualAliasPhysicalPhase432 L (fun i=>(p i:ℂ)) a r)*
          actualAliasPhysicalPhase432 L (fun i=>(p i:ℂ)) b r):=by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro r _
      ring
    _=_:=by
      simp_rw [horth]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_eq_single a]
      · simp; ring
      · intro b _ hb
        simp [Ne.symm hb]
      · simp

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldAliasPhaseRealConj432
#print axioms Step17Source.Occupied.HardTwo.actualOldAliasCellGram432
