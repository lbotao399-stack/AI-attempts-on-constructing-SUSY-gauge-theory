import ActualHistoryPoleAnalytic432
import ActualHistoryRealPrincipalFactors432

/-! Absolute literal fixed-history analytic split on the entire
enlarged REAL cube, including harmonic momentum. Every required
nonprincipal denominator is now discharged by actual punctured
real alias safety; no arbitrary analytic prior or pole premise.
Extension to a uniform complex neighborhood uses compactness. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators

def ActualHistoryPoleAnalyticRealCube432 (S:ActualDiagonalPoleSplit):Prop:=
  ∀p,ActualHistoryRealCube432 p→ActualHistoryPoleAnalyticAt432 S p

theorem actualHardHistoryAnalyticRealCube432:
    ActualHistoryPoleAnalyticRealCube432 actualHardTwoPoleSplit:=by
  intro p hp
  apply actualHardTwoPoleAnalyticAt432
  intro l hl
  exact actualHistoryDeltaNonzero432 _
    (actualHistoryNonprincipalRealPuncture432 2 (by decide) p hp l
      (Finset.mem_erase.mp hl).1)

theorem actualOrdinaryHistoryAnalyticRealCube432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(hS:ActualHistoryRealPoleSafe432 S)
    (hA:ActualHistoryPoleAnalyticRealCube432 S):
    ActualHistoryPoleAnalyticRealCube432 (actualOrdinaryPoleStep S step):=by
  intro p hp
  apply actualOrdinaryPoleStepAnalyticAt432
  · exact hA _ (actualHistoryRealCubeScale432 step.L step.hL p hp)
  · intro l _
    exact hA _ (actualHistoryAliasRealCube432 step.L step.hL p hp l)
  · intro l hl
    exact hS _ (actualHistoryNonprincipalRealPuncture432 step.L step.hL p hp l
      (Finset.mem_erase.mp hl).1)

theorem actualHistoryFoldAnalyticRealCube432
    (steps:List ActualOrdinaryHistoryStep)(S:ActualDiagonalPoleSplit)
    (hS:ActualHistoryRealPoleSafe432 S)(hA:ActualHistoryPoleAnalyticRealCube432 S):
    ActualHistoryPoleAnalyticRealCube432 (steps.foldl actualOrdinaryPoleStep S):=by
  induction steps generalizing S with
  | nil=>exact hA
  | cons step tail ih=>
    rw [List.foldl_cons]
    exact ih (actualOrdinaryPoleStep S step)
      (actualOrdinaryHistoryRealPoleSafe432 S step hS)
      (actualOrdinaryHistoryAnalyticRealCube432 S step hS hA)

theorem actualDiagonalHistoryAnalyticRealCube432
    (steps:List ActualOrdinaryHistoryStep):
    ActualHistoryPoleAnalyticRealCube432 (actualDiagonalHistory steps):=
  actualHistoryFoldAnalyticRealCube432 steps actualHardTwoPoleSplit
    actualHardHistoryRealPoleSafe432 actualHardHistoryAnalyticRealCube432

/-- Principal line/box nonzero and actual b/a nonzero plus genuine
principal-chain identity, jointly propagated at fixed real cube.
The same source applies at both p and -p. -/
def ActualHistoryPrincipalSafeRealCube432 (S:ActualDiagonalPoleSplit):Prop:=
  ∀p,ActualHistoryRealCube432 p→
    S.b p≠0 ∧ (∀i,S.a p i≠0) ∧ ActualRegularHistoryPrincipalChainAt432 S p

theorem actualHardHistoryPrincipalSafe432:
    ActualHistoryPrincipalSafeRealCube432 actualHardTwoPoleSplit:=by
  intro p hp
  have hL:=actualHistLinePrincipalNonzero432 2 (by decide) p hp
  have hR:∀i,histLine 2 (-(histScale 2 p)) i≠0:=by
    rw [←actualHistLineNegativeScale432]
    exact actualHistLinePrincipalNonzero432 2 (by decide) (-p)
      (actualHistoryRealCubeNeg432 p hp)
  refine ⟨by norm_num [actualHardTwoPoleSplit],?_,actualHardTwoPrincipalChain432 p hL hR⟩
  intro i
  change histLine 2 (histScale 2 p) i*histLine 2 (histScale 2 (-p)) i/4≠0
  rw [actualHistLineNegativeScale432]
  exact div_ne_zero (mul_ne_zero (hL i) (hR i)) (by norm_num)

theorem actualOrdinaryHistoryPrincipalSafe432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (hS:ActualHistoryPrincipalSafeRealCube432 S):
    ActualHistoryPrincipalSafeRealCube432 (actualOrdinaryPoleStep S step):=by
  intro p hp
  let k:=histScale step.L p
  have hk:ActualHistoryRealCube432 k:=actualHistoryRealCubeScale432 step.L step.hL p hp
  have hk':ActualHistoryRealCube432 (-k):=actualHistoryRealCubeNeg432 k hk
  have hB:=actualHistBoxPrincipalNonzero432 step.L step.hL p hp
  have hB':histBox step.L (-k)≠0:=by
    rw [←actualHistLineNegativeScale432]
    exact actualHistBoxPrincipalNonzero432 step.L step.hL (-p)
      (actualHistoryRealCubeNeg432 p hp)
  have hL:=actualHistLinePrincipalNonzero432 step.L step.hL p hp
  have hR:∀i,histLine step.L (-k) i≠0:=by
    rw [←actualHistLineNegativeScale432]
    exact actualHistLinePrincipalNonzero432 step.L step.hL (-p)
      (actualHistoryRealCubeNeg432 p hp)
  refine ⟨mul_ne_zero (hS k hk).1 (pow_ne_zero _ hB),?_,?_⟩
  · intro i
    change histFilter step.L step.J k i*histFilterStar step.L step.J k i*S.a k i/
      (step.L:ℂ)^2≠0
    unfold histFilter histFilterStar
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero
        (mul_ne_zero (pow_ne_zero _ hB) (hL i))
        (mul_ne_zero (pow_ne_zero _ hB') (hR i))) ((hS k hk).2.1 i))
      (pow_ne_zero _ (by exact_mod_cast step.hL.ne'))
  · exact actualOrdinaryPrincipalChainStep432 S step p (hS k hk).2.2
      (hS k hk).2.1 (hS k hk).1 (hS (-k) hk').1 hB hB' hL hR

theorem actualHistoryFoldPrincipalSafe432
    (steps:List ActualOrdinaryHistoryStep)(S:ActualDiagonalPoleSplit)
    (hS:ActualHistoryPrincipalSafeRealCube432 S):
    ActualHistoryPrincipalSafeRealCube432 (steps.foldl actualOrdinaryPoleStep S):=by
  induction steps generalizing S with
  | nil=>exact hS
  | cons step tail ih=>
    rw [List.foldl_cons]
    exact ih (actualOrdinaryPoleStep S step) (actualOrdinaryHistoryPrincipalSafe432 S step hS)

theorem actualDiagonalHistoryPrincipalSafe432 (steps:List ActualOrdinaryHistoryStep):
    ActualHistoryPrincipalSafeRealCube432 (actualDiagonalHistory steps):=
  actualHistoryFoldPrincipalSafe432 steps actualHardTwoPoleSplit actualHardHistoryPrincipalSafe432

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualDiagonalHistoryAnalyticRealCube432
#print axioms Step17Source.Occupied.HardTwo.actualDiagonalHistoryPrincipalSafe432
