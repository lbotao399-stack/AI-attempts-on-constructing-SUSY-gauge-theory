import ActualOrdinaryCorrectedComplementDeficitDecomposition432
import ActualOrdinaryAliasRootZero432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix
theorem actualOldFineComplementHarmonic432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(hJ:0<step.J)(l:HistAlias step.L):
    actualOrdinaryFineComplement432 S step 0 l=0:=by
  unfold actualOrdinaryFineComplement432
  by_cases hl:l=histPrincipalAlias step.L step.hL
  · subst l
    have hk:histScale step.L 0=0:=by funext i; simp [histScale]
    rw [histAliasPrincipalMomentum,hk]
    have hD:histDnext 2 (0:HistMomentum)=0:=by
      ext I J
      simp [histDnext,histQ]
    simp [hD]
  · have h:= (actualNonprincipalHarmonicZero_fromLiteralBox S step hJ l hl).2
    simp [actualRegularTAlias,hl,h]
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldFineComplementHarmonic432
