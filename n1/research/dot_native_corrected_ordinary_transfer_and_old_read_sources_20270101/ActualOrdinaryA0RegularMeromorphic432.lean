import ActualOrdinaryA0MeromorphicScalarRebind432

/-! Actual regular A0 is the exact pole-removed componentwise
meromorphic expression on the admitted punctured principal box.
This uses the actual physical alias and no harmonic division. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators

def actualA0MerExpanded432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (l:HistAlias step.L):Matrix (Fin 4) (Fin 4) ℂ:=
  let O:=actualOrdinaryPoleStep S step
  let k:=histAliasMomentum step.L p l
  fun i j=>
    (if i=j then S.Gmer k i*histFilterStar step.L step.J k i/
      ((step.L:ℂ)^4*O.Gmer p i) else 0)+
    histQ k i*((actualA0MerWeight432 S step p l-actualA0MerCl432 S step p l i)/O.s p)*
      histQstar p j/(O.Ghat p j*actualRegularHscalar O p)

theorem actualA0MerDiagPrincipal432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(i:Fin 4)
    (hs:S.s (histScale step.L p)≠0)
    (hG:(actualOrdinaryPoleStep S step).Ghat p i≠0):
    let O:=actualOrdinaryPoleStep S step
    let k:=histScale step.L p
    S.Gmer k i*histFilterStar step.L step.J k i/((step.L:ℂ)^4*O.Gmer p i)=
    S.Ghat k i*histFilterStar step.L step.J k i/((step.L:ℂ)^2*O.Ghat p i):=by
  have hL:(step.L:ℂ)≠0:=by exact_mod_cast step.hL.ne'
  change _=_
  simp only [ActualDiagonalPoleSplit.Gmer]
  change (S.Ghat (histScale step.L p) i/S.s (histScale step.L p))*
      histFilterStar step.L step.J (histScale step.L p) i/
      ((step.L:ℂ)^4*((actualOrdinaryPoleStep S step).Ghat p i/
        ((step.L:ℂ)^2*S.s (histScale step.L p))))=_
  field_simp [hL,hs,hG] <;> ring

theorem actualA0MerDiagOther432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(l:HistAlias step.L)(i:Fin 4)
    (hs:S.s (histScale step.L p)≠0)
    (hG:(actualOrdinaryPoleStep S step).Ghat p i≠0):
    let O:=actualOrdinaryPoleStep S step
    let k:=histAliasMomentum step.L p l
    S.Gmer k i*histFilterStar step.L step.J k i/((step.L:ℂ)^4*O.Gmer p i)=
    S.Gmer k i*histFilterStar step.L step.J k i*O.s p/((step.L:ℂ)^4*O.Ghat p i):=by
  have hL:(step.L:ℂ)≠0:=by exact_mod_cast step.hL.ne'
  have hO:(actualOrdinaryPoleStep S step).s p≠0:=mul_ne_zero (pow_ne_zero _ hL) hs
  change _=_
  rw [show (actualOrdinaryPoleStep S step).Gmer p i=
    (actualOrdinaryPoleStep S step).Ghat p i/(actualOrdinaryPoleStep S step).s p from rfl]
  field_simp [hL,hO,hG] <;> ring

/-- Actual native regular alias symbols and the expanded expression
agree entry by entry on their actual punctured domain. -/
theorem actualA0RegularMeromorphic432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(l:HistAlias step.L)
    (hs:S.s (histScale step.L p)≠0)(hκ:step.κ≠0)
    (hb:histLocalBoxPower step (histScale step.L p)≠0)
    (hv:histVregular S step p≠0)
    (hG:∀i,(actualOrdinaryPoleStep S step).Ghat p i≠0):
    actualRegularA0Alias S step p l=actualA0MerExpanded432 S step p l:=by
  classical
  by_cases hp:l=histPrincipalAlias step.L step.hL
  · subst l
    ext i j
    unfold actualRegularA0Alias actualA0PrincipalSymbol actualA0MerExpanded432
    rw [if_pos rfl,histAliasPrincipalMomentum]
    rw [actualA0MerPrincipalQuotient432 S step p i hs hκ hb hv (hG i)]
    rw [actualA0MerDiagPrincipal432 S step p i hs (hG i)]
  · ext i j
    unfold actualRegularA0Alias actualA0NonprincipalSymbol actualA0MerExpanded432
    rw [if_neg hp,actualA0MerOtherQuotient432 S step p l i hs hv (hG i),
      actualA0MerDiagOther432 S step p l i hs (hG i)]
    ring

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualA0RegularMeromorphic432
