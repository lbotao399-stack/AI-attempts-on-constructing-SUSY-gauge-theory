import ActualOldBareRealHistoryCore432
import ActualHistoryCumulativeNoiseRoster432

/-! Literal flagship original bare ordinary history (6),(8) of
proofs/gauge/linear-flow.md at bcba3c63. The true native primary
history stores principal pole data, whereas this fold stores the
direct meromorphic diagonal covariance. On the physical real
punctured momentum domain they agree for every actual ordinary
step with the SAME fixed noise alpha and literal centered Q1.
At zero both actual regular metrics use the harmonic identity,
not a value produced by totalized meromorphic division. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

abbrev RawTopFlagshipG432:=HistMomentum→Fin 4→ℂ

def rawTopFlagshipBareG432:RawTopFlagshipG432:=
  fun p _=>(histDelta p)⁻¹

def rawTopFlagshipOrdinaryGStep432(alpha:ℝ)
    (g:RawTopFlagshipG432)(s:ActualOrdinaryHistoryStep):RawTopFlagshipG432:=
  fun p i=>(∑l:HistAlias s.L,
    let k:=histAliasMomentum s.L p l
    histFilter s.L s.J k i*histFilterStar s.L s.J k i*g k i)/(s.L:ℂ)^4+
      (alpha:ℂ)⁻¹

def rawTopFlagshipHistoryG432(alpha:ℝ)(steps:List ActualOrdinaryHistoryStep):RawTopFlagshipG432:=
  steps.foldl (rawTopFlagshipOrdinaryGStep432 alpha) rawTopFlagshipBareG432

theorem rawTopFlagshipHistoryGfoldEq432(alpha:ℝ)(ha:0<alpha)
    (steps:List ActualOrdinaryHistoryStep)
    (S:ActualDiagonalPoleSplit)(g:RawTopFlagshipG432)
    (hS:ActualHistoryRealPoleSafe432 S)
    (hG:∀p,ActualHistoryRealPuncture432 p→∀i,S.Gmer p i=g p i)
    (hNoise:∀s∈steps,s.κ=alpha):
    ∀p,ActualHistoryRealPuncture432 p→∀i,
      (steps.foldl actualOrdinaryPoleStep S).Gmer p i=
      (steps.foldl (rawTopFlagshipOrdinaryGStep432 alpha) g) p i:=by
  induction steps generalizing S g with
  | nil=>exact hG
  | cons s steps ih=>
    apply ih (actualOrdinaryPoleStep S s) (rawTopFlagshipOrdinaryGStep432 alpha g s)
    · exact actualOrdinaryHistoryRealPoleSafe432 S s hS
    · intro p hp i
      have hκ:=hNoise s (by simp)
      rw [actualOrdinaryGmerRecursion S s p i
        (hS _ (actualHistoryScalePuncture432 s.L s.hL p hp))
        (by rw [hκ];exact ha.ne'),hκ]
      unfold rawTopFlagshipOrdinaryGStep432
      congr 2
      apply Finset.sum_congr rfl
      intro l _
      dsimp only
      rw [hG _ (actualHistoryAliasPhysicalPuncture432 s.L s.hL p hp l) i]
    · intro t ht;exact hNoise t (by simp [ht])

theorem rawTopFlagshipOriginalHistoryG432(alpha:ℝ)(ha:0<alpha)
    (steps:List ActualOrdinaryHistoryStep)(hNoise:∀s∈steps,s.κ=alpha)
    (p:HistMomentum)(hp:ActualHistoryRealPuncture432 p)(i:Fin 4):
    (actualOldDiagonalHistory432 steps).Gmer p i=rawTopFlagshipHistoryG432 alpha steps p i:=by
  unfold actualOldDiagonalHistory432 rawTopFlagshipHistoryG432
  apply rawTopFlagshipHistoryGfoldEq432 alpha ha steps
    actualOldBarePoleSplit432 rawTopFlagshipBareG432
  · rw [actualOldBareSourceEqual432]
    exact actualOrdinaryBareRealPoleSafe432
  · intro q hq j
    simp [actualOldBarePoleSplit432,ActualDiagonalPoleSplit.Gmer,
      ActualDiagonalPoleSplit.Ghat,rawTopFlagshipBareG432,one_div]
  · exact hNoise
  · exact hp

/-- Flagship (8), actual ordinary direct meromorphic history. -/
def rawTopFlagshipMetricEntry432(alpha:ℝ)(steps:List ActualOrdinaryHistoryStep)
    (p:HistMomentum)(i j:Fin 4):ℂ:=
  if p=0 then 1 else
    1/(rawTopFlagshipHistoryG432 alpha steps p i*
      rawTopFlagshipHistoryG432 alpha steps p j*
      (∑k:Fin 4,histQ p k*histQstar p k/rawTopFlagshipHistoryG432 alpha steps p k))

/-- The full actual regular primary H entry is literally the
flagship original diagonal H on the real physical cube,
not just equality on the closed two-form subspace. -/
theorem rawTopFlagshipOriginalHistoryH432(alpha:ℝ)(ha:0<alpha)
    (steps:List ActualOrdinaryHistoryStep)(hNoise:∀s∈steps,s.κ=alpha)
    (hL:∀s∈steps,1<s.L)(p:HistMomentum)(hp:ActualHistoryRealCube432 p)
    (i j:Fin 4)(hij:i≠j):
    actualRegularHentry (actualOldDiagonalHistory432 steps) p
      ⟨{i,j},by simp [hij]⟩=
      rawTopFlagshipMetricEntry432 alpha steps p i j:=by
  let S:=actualOldDiagonalHistory432 steps
  have hκ:∀s∈steps,0<s.κ:=fun s hs=>by rw [hNoise s hs];exact ha
  by_cases hz:p=0
  · subst p
    have hn:=actualOldHistoryNormalized432 steps
    have hh:=actualRegularHAtZero S hn
    have he:=congrArg (fun M:Matrix (HistFace 2) (HistFace 2) ℂ=>
      M ⟨{i,j},by simp [hij]⟩ ⟨{i,j},by simp [hij]⟩) hh
    simpa [actualRegularHsymbol,rawTopFlagshipMetricEntry432,S] using he
  · have hpunc:=actualHistoryRealCubePunctureOfNonzero432 p hp hz
    have hs: S.s p≠0:=(actualOldHistoryRealSeam432 steps hL).1 p hpunc
    have hb:=actualOldHistoryPrincipalSafe432 steps p hp
    have hb':=actualOldHistoryPrincipalSafe432 steps (-p) (actualHistoryRealCubeNeg432 p hp)
    have hPos:=actualOldHistoryPositiveSplit432 steps hκ p hp
    rw [actualRegularHentryPhysicalSeamRead432 S p hs
      (mul_ne_zero hb.1 hb'.1) hb.2.1
      (fun k=>actualHistPosNonzero432 (actualHistoryGhatPositive432 S p hPos k))
      hb.2.2 i j hij]
    unfold rawTopFlagshipMetricEntry432
    rw [if_neg hz]
    unfold actualHistoryMerRho432
    simp_rw [show ∀k,S.Gmer p k=rawTopFlagshipHistoryG432 alpha steps p k from
      fun k=>rawTopFlagshipOriginalHistoryG432 alpha ha steps hNoise p hpunc k]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.rawTopFlagshipOriginalHistoryG432
#print axioms Step17Source.Occupied.HardTwo.rawTopFlagshipOriginalHistoryH432
