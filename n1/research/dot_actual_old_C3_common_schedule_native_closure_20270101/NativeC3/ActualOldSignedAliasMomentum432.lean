import ActualHistoryExteriorSignedSharp432
import ActualHistoryEvenMetric432

/-! Actual odd ordinary signed alias action, keeping the literal
centered residue and predecessor phase. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

def actualOldSignedAliasEquiv432 (L:ℕ)(σ:HistSignedCoord):Equiv.Perm (HistAlias L) where
  toFun l j:=if σ.2 (σ.1.symm j) then (l (σ.1.symm j)).rev else l (σ.1.symm j)
  invFun l i:=if σ.2 i then (l (σ.1 i)).rev else l (σ.1 i)
  left_inv:=by
    intro l;funext i
    simp only [Equiv.symm_apply_apply]
    split <;> simp_all
  right_inv:=by
    intro l;funext j
    simp only [Equiv.apply_symm_apply]
    split <;> simp_all

theorem actualOldSignedAliasAtAxis432 (L:ℕ)(σ:HistSignedCoord)(l:HistAlias L)(i:Fin 4):
    actualOldSignedAliasEquiv432 L σ l (σ.1 i)=if σ.2 i then (l i).rev else l i:=by
  simp [actualOldSignedAliasEquiv432]

theorem actualOldSignedAliasPrincipal432 (L:ℕ)(hL:0<L)(hodd:L%2=1)(σ:HistSignedCoord):
    actualOldSignedAliasEquiv432 L σ (histPrincipalAlias L hL)=histPrincipalAlias L hL:=by
  funext j
  obtain ⟨i,rfl⟩:=σ.1.surjective j
  rw [actualOldSignedAliasAtAxis432]
  split
  · apply Fin.ext
    simp [histPrincipalAlias,Fin.val_rev]
    omega
  · rfl

theorem actualOldSignedAliasMomentum432 (L:ℕ)(hodd:L%2=1)(σ:HistSignedCoord)(p:HistMomentum)
    (l:HistAlias L):histAliasMomentum L (histSignedMomentum σ p) (actualOldSignedAliasEquiv432 L σ l)=
      histSignedMomentum σ (histAliasMomentum L p l):=by
  funext j
  obtain ⟨i,rfl⟩:=σ.1.surjective j
  unfold histAliasMomentum histSignedMomentum
  rw [actualOldSignedAliasAtAxis432]
  simp only [Equiv.symm_apply_apply,histAxisSign]
  by_cases h:σ.2 i
  · simp only [h,if_true,Fin.val_rev]
    have hc:(((L-((l i).val+1):ℕ):ℂ)-(((L-1)/2:ℕ):ℂ))=
       -(((l i).val:ℂ)-(((L-1)/2:ℕ):ℂ)):=by
      have hh:((L-((l i).val+1):ℕ):ℤ)-(((L-1)/2:ℕ):ℤ)=
        -(((l i).val:ℤ)-(((L-1)/2:ℕ):ℤ)):=by have hi:=(l i).isLt;omega
      exact_mod_cast hh
    rw [hc]
    ring
  · simp [h]

theorem actualOldSignedScale432 (L:ℕ)(σ:HistSignedCoord)(p:HistMomentum):
    histScale L (histSignedMomentum σ p)=histSignedMomentum σ (histScale L p):=by
  funext i
  simp [histScale,histSignedMomentum,mul_div_assoc]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldSignedAliasMomentum432
#print axioms Step17Source.Occupied.HardTwo.actualOldSignedAliasPrincipal432
