import ActualHistoryAliasSeam432
import ActualRegularHistoryPrincipalChain432

/-! Hard-two bare covariance keeps all 16 true aliases once, no
hard noise. On safe overlaps the regular actual H entries equal
the physical G_i G_j rho expression, so seam identity follows
from physical covariance periodicity and q periodicity, never
from principal s,a,b,R individually. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualHardTwoPoleFullCovariance432
    (p:HistMomentum)(i:Fin 4)(hs:histDelta (histScale 2 p)≠0):
    actualHardTwoPoleSplit.Gmer p i=
      (∑l:HistAlias 2,
        let k:=histAliasMomentum 2 p l
        histLine 2 k i*histLine 2 (-k) i/histDelta k)/16:=by
  classical
  let l0:=histPrincipalAlias 2 (by decide)
  let f:=fun l:HistAlias 2=>
    let k:=histAliasMomentum 2 p l
    histLine 2 k i*histLine 2 (-k) i/histDelta k
  have hsum:(∑l:HistAlias 2,f l)=∑l∈Finset.univ.erase l0,f l+f l0:=
    (Finset.sum_erase_add _ _ (Finset.mem_univ l0)).symm
  change _=(∑l,f l)/16
  rw [hsum]
  have hpf:histAliasMomentum 2 p l0=histScale 2 p:=histAliasPrincipalMomentum 2 (by decide) p
  unfold ActualDiagonalPoleSplit.Gmer ActualDiagonalPoleSplit.Ghat actualHardTwoPoleSplit
  simp only [f,hpf]
  field_simp [hs]
  ring

theorem actualHardTwoCovarianceSeam432 (p:HistMomentum)(axis i:Fin 4)
    (hs:histDelta (histScale 2 p)≠0)
    (hs':histDelta (histScale 2 (actualHistoryMomentumTranslate432 p (Pi.single axis 1)))≠0):
    actualHardTwoPoleSplit.Gmer
      (actualHistoryMomentumTranslate432 p (Pi.single axis 1)) i=
      actualHardTwoPoleSplit.Gmer p i:=by
  rw [actualHardTwoPoleFullCovariance432 _ i hs',
    actualHardTwoPoleFullCovariance432 p i hs]
  congr 1
  let f:=fun l:HistAlias 2=>
    let k:=histAliasMomentum 2 p l
    histLine 2 k i*histLine 2 (-k) i/histDelta k
  calc
    _=∑l:HistAlias 2,f (actualHistoryAliasShift432 2 (by decide) axis l):=by
      apply Finset.sum_congr rfl
      intro l _
      dsimp [f]
      rw [actualHistoryAliasMomentumSeam432 2 (by decide) p axis l,
        actualHistoryNegTranslate432,actualHistLinePeriod432,
        actualHistLinePeriod432,actualHistDeltaPeriod432]
    _=∑l:HistAlias 2,f l:=(actualHistoryAliasShift432 2 (by decide) axis).sum_comp f

/-- Exact two-form H entry away the principal pole and zeros;
extend analytically via the actual regular formula, not Lean
division by zero at harmonic. -/
theorem actualRegularHentryPhysicalSeamRead432 (S:ActualDiagonalPoleSplit)(p:HistMomentum)
    (hs:S.s p≠0)(hb:S.b p*S.b (-p)≠0)
    (ha:∀i,S.a p i≠0)(hG:∀i,S.Ghat p i≠0)
    (hchain:ActualRegularHistoryPrincipalChainAt432 S p)
    (i j:Fin 4)(hij:i≠j):
    actualRegularHentry S p
      ⟨{i,j},by simp [hij]⟩=
      1/(S.Gmer p i*S.Gmer p j*actualHistoryMerRho432 S p):=by
  unfold actualRegularHentry
  simp only
  rw [Finset.prod_insert (by simp [hij]),Finset.prod_singleton,
    ←actualRegularHSeamDenominator432 S p hs hb ha hG hchain i j]
  congr 1
  ring

/-- Native algebra for the actual overlap: if the full physical
meromorphic covariance has been shown to agree by actual alias
permutation, the regular H symbol agrees too. The exact local
analytic continuation of the actual symbol remains separate. -/
theorem actualRegularHentrySeamAgreement432
    (S:ActualDiagonalPoleSplit)(p:HistMomentum)(axis:Fin 4)
    (hs:S.s p≠0)(hb:S.b p*S.b (-p)≠0)
    (ha:∀i,S.a p i≠0)(hG:∀i,S.Ghat p i≠0)
    (hchain:ActualRegularHistoryPrincipalChainAt432 S p)
    (hs':S.s (actualHistoryMomentumTranslate432 p (Pi.single axis 1))≠0)
    (hb':S.b (actualHistoryMomentumTranslate432 p (Pi.single axis 1))*
      S.b (-(actualHistoryMomentumTranslate432 p (Pi.single axis 1)))≠0)
    (ha':∀i,S.a (actualHistoryMomentumTranslate432 p (Pi.single axis 1)) i≠0)
    (hG':∀i,S.Ghat (actualHistoryMomentumTranslate432 p (Pi.single axis 1)) i≠0)
    (hchain':ActualRegularHistoryPrincipalChainAt432 S
      (actualHistoryMomentumTranslate432 p (Pi.single axis 1)))
    (hCov:∀i,S.Gmer (actualHistoryMomentumTranslate432 p (Pi.single axis 1)) i=S.Gmer p i):
    actualRegularHsymbol S (actualHistoryMomentumTranslate432 p (Pi.single axis 1))=
      actualRegularHsymbol S p:=by
  have hR:actualHistoryMerRho432 S (actualHistoryMomentumTranslate432 p (Pi.single axis 1))=
      actualHistoryMerRho432 S p:=by
    simp [actualHistoryMerRho432,actualHistQPeriod432,actualHistQStarPeriod432,hCov]
  funext a
  funext b
  by_cases hab:a=b
  · subst b
    simp only [actualRegularHsymbol,Matrix.diagonal_apply_eq]
    obtain ⟨i,j,hij,hij'⟩:=Finset.card_eq_two.mp a.property
    have hface:a=⟨{i,j},by simp [hij]⟩:=Subtype.ext hij'
    rw [hface,actualRegularHentryPhysicalSeamRead432 S _ hs' hb' ha' hG' hchain' i j hij,
      actualRegularHentryPhysicalSeamRead432 S p hs hb ha hG hchain i j hij,hCov,hCov,hR]
  · simp [actualRegularHsymbol,Matrix.diagonal_apply,hab]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHardTwoCovarianceSeam432
#print axioms Step17Source.Occupied.HardTwo.actualRegularHentrySeamAgreement432
