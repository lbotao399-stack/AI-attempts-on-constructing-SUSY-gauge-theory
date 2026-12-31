import ActualOrdinaryRegularDualColumnSymbol432

/-! Exact scalar principal metric difference client. This imports the corrected
incoming-metric HDeltaEntry source (not the archived stale outgoing prefactor).
The two-face is the actual sorted HistFace 2, and the exact actual one-step
Ghat identity supplies numerator/remainder, no arbitrary covariance.
Source candidate only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators

theorem actualCorrectedHDeltaPair432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(I:HistFace 2)
    (i j:Fin 4)(hij:i<j)(hI:I.val={i,j})(hκ:step.κ≠0)
    (hi:(actualOrdinaryPoleStep S step).Ghat p i≠0)
    (hj:(actualOrdinaryPoleStep S step).Ghat p j≠0):
    let O:=actualOrdinaryPoleStep S step
    O.s p*actualHDeltaEntry S step p I =
      actualRegularHentry S (histScale step.L p) I *
        (1-histOneStepNumerator S step p i*histOneStepNumerator S step p j /
          (O.Ghat p i*O.Ghat p j)):=by
  dsimp only
  have hne:i≠j:=ne_of_lt hij
  have hji: ¬j<i:=not_lt_of_ge hij.le
  have hai:=histOneStepGhatIdentity S step p i hκ
  have haj:=histOneStepGhatIdentity S step p j hκ
  simp only [actualHDeltaEntry, hI]
  simp only [Finset.sum_insert (by simp [hne]),Finset.sum_singleton,
    hij,hji,lt_irrefl,if_true,if_false,zero_add,add_zero]
  field_simp [hi,hj]
  rw [hai,haj]
  ring

/-- Exact principal filter ratio on the same literal two-face. No s^{-1}
occurs: this identity is valid whenever the actual positive regular factors
are nonzero, including harmonic p=0. -/
theorem actualPrincipalMetricRatio432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(I:HistFace 2)
    (i j:Fin 4)(hij:i<j)(hI:I.val={i,j})
    (hhin:actualRegularHscalar S (histScale step.L p)≠0)
    (hhout:actualRegularHscalar (actualOrdinaryPoleStep S step) p≠0)
    (hgi:S.Ghat (histScale step.L p) i≠0)
    (hgj:S.Ghat (histScale step.L p) j≠0)
    (hi:(actualOrdinaryPoleStep S step).Ghat p i≠0)
    (hj:(actualOrdinaryPoleStep S step).Ghat p j≠0):
    let O:=actualOrdinaryPoleStep S step
    let k:=histScale step.L p
    (actualY0Regular S step p/(step.L:ℂ)^4)*histF2Entry step k I*
      histF2Entry step (-k) I*actualRegularHentry O p I =
    actualRegularHentry S k I *
      (histOneStepNumerator S step p i*histOneStepNumerator S step p j /
       (O.Ghat p i*O.Ghat p j)):=by
  dsimp only
  have hne:i≠j:=ne_of_lt hij
  have hL:(step.L:ℂ)≠0:=by exact_mod_cast step.hL.ne'
  simp only [actualY0Regular,histF2Entry,actualRegularHentry,hI,
    Finset.prod_insert (by simp [hne]),Finset.prod_singleton,
    histOneStepNumerator,histLocalBoxPower,histFilterStar,histFilter]
  field_simp [hhin,hhout,hgi,hgj,hi,hj,hL]
  ring

/-- The literal stored Hdelta is exactly the divisible principal metric
numerator; unlike the stale outgoing-prefactor source, this follows from
actual principal recursion and actual filter ratio. -/
theorem actualPrincipalMetricDifference432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(I:HistFace 2)
    (i j:Fin 4)(hij:i<j)(hI:I.val={i,j})(hκ:step.κ≠0)
    (hhin:actualRegularHscalar S (histScale step.L p)≠0)
    (hhout:actualRegularHscalar (actualOrdinaryPoleStep S step) p≠0)
    (hgi:S.Ghat (histScale step.L p) i≠0)
    (hgj:S.Ghat (histScale step.L p) j≠0)
    (hi:(actualOrdinaryPoleStep S step).Ghat p i≠0)
    (hj:(actualOrdinaryPoleStep S step).Ghat p j≠0):
    let O:=actualOrdinaryPoleStep S step
    let k:=histScale step.L p
    O.s p*actualHDeltaEntry S step p I =
      actualRegularHentry S k I -
       (actualY0Regular S step p/(step.L:ℂ)^4)*histF2Entry step k I*
         histF2Entry step (-k) I*actualRegularHentry O p I:=by
  dsimp only
  rw [actualCorrectedHDeltaPair432 S step p I i j hij hI hκ hi hj,
    actualPrincipalMetricRatio432 S step p I i j hij hI hhin hhout hgi hgj hi hj]
  ring

end Step17Source.Occupied.HardTwo
