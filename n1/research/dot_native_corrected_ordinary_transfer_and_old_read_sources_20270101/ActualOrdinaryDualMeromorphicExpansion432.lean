import ActualOrdinaryDualPrincipalMatrixFactors432

/-! Literal meromorphic T of primary (8.20) on actual safe punctured
aliases. The complement has both true factors L^-4. The nonprincipal
regular column identity is an exact matrix scalar expansion; the
principal identity uses corrected incoming Hdelta in a separate leaf.
Source candidate, no native replay. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators

def actualOrdinaryMerRhoT432 (S:ActualDiagonalPoleSplit)(p:HistMomentum):ℂ:=
  S.s p^2*actualRegularHscalar S p

def actualOrdinaryMerPi432 (O:ActualDiagonalPoleSplit)(p:HistMomentum):Matrix (HistFace 2) (HistFace 2) ℂ:=
  actualRegularHsymbol O p*histD1 p*actualHistGmerDiag432 O p*histD1star p

def actualOrdinaryMerT432 (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (p:HistMomentum)(l:HistAlias step.L):Matrix (HistFace 2) (HistFace 2) ℂ:=
  let O:=actualOrdinaryPoleStep S step
  let k:=histAliasMomentum step.L p l
  (1/(step.L:ℂ)^4) • (actualRegularHsymbol S k*histD1 k*actualHistGmerDiag432 S k*
    histF1Diag step (-k)*histD1star p)+
  (histLocalBoxPower step k*histLocalBoxPower step (-k)/
    ((step.L:ℂ)^8*actualOrdinaryMerRhoT432 S k)) •
    (histF2Diag step (-k)*(actualOrdinaryMerRhoT432 O p • (1-actualOrdinaryMerPi432 O p)))

/-- Actual meromorphic projection numerator, expanding G'=Ghat'/s'
only on its genuine safe domain. -/
theorem actualOrdinaryMerPiScaled432 (O:ActualDiagonalPoleSplit)(p:HistMomentum)
    (hs:O.s p≠0):
    actualOrdinaryMerRhoT432 O p • (1-actualOrdinaryMerPi432 O p)=
      (O.s p^2*actualRegularHscalar O p) • (1:Matrix (HistFace 2) (HistFace 2) ℂ)-
      (O.s p*actualRegularHscalar O p) •
        (actualRegularHsymbol O p*histD1 p*actualHistGhatDiag432 O p*histD1star p):=by
  unfold actualOrdinaryMerRhoT432 actualOrdinaryMerPi432
  rw [actualHistGmerDiagEq432]
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_sub,smul_smul]
  have hc:O.s p^2*actualRegularHscalar O p*(O.s p)⁻¹=
      O.s p*actualRegularHscalar O p:=by
    field_simp [hs] <;> ring
  rw [hc]

/-- Nonprincipal actual native expression is exactly (8.20) with
no hidden deletion of the outer L^-4. -/
theorem actualOrdinaryMerTNonprincipal432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(l:HistAlias step.L)
    (h: l≠histPrincipalAlias step.L step.hL)
    (hs:(actualOrdinaryPoleStep S step).s p≠0):
    actualRegularTAlias S step p l=actualOrdinaryMerT432 S step p l:=by
  unfold actualRegularTAlias
  rw [if_neg h]
  unfold actualOrdinaryMerT432
  dsimp only
  rw [actualOrdinaryMerPiScaled432 _ _ hs]
  rfl

/-- Actual principal Y coefficient (including the outer L^-4) after
the exact s'=L²s history step. No harmonic 0/0 assertion. -/
theorem actualOrdinaryMerTPrincipalFactor432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hs:S.s (histScale step.L p)≠0)
    (hh:actualRegularHscalar S (histScale step.L p)≠0):
    let k:=histScale step.L p
    let O:=actualOrdinaryPoleStep S step
    (histLocalBoxPower step k*histLocalBoxPower step (-k)/
      ((step.L:ℂ)^8*actualOrdinaryMerRhoT432 S k))*actualOrdinaryMerRhoT432 O p=
      actualY0Regular S step p/(step.L:ℂ)^4:=by
  dsimp only
  have hL:(step.L:ℂ)≠0:=by exact_mod_cast step.hL.ne'
  unfold actualOrdinaryMerRhoT432 actualY0Regular
  change (histLocalBoxPower step (histScale step.L p)*
    histLocalBoxPower step (-(histScale step.L p))/
      ((step.L:ℂ)^8*(S.s (histScale step.L p)^2*actualRegularHscalar S (histScale step.L p))))*
    (((step.L:ℂ)^2*S.s (histScale step.L p))^2*
      actualRegularHscalar (actualOrdinaryPoleStep S step) p)=_
  field_simp [hL,hs,hh] <;> ring

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryMerTNonprincipal432
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryMerTPrincipalFactor432
