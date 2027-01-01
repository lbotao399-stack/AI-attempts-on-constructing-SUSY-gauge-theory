import ActualOldBareRealHistoryCore432
import ActualOrdinaryCorrectedTAliasAnalytic432

/-! The literal original actual old A0 and corrected T principal
analytic normalization: remove their true L^-1 and L^-2 respectively.
This proves the actual symbol's harmonic identity, not merely a
generic smooth reference, retaining all original chronological steps. -/
noncomputable section
open scoped BigOperators Matrix Matrix.Norms.Elementwise
namespace Step17Source.Occupied.HardTwo

private theorem oldPrincipalRealZeroCube432 : ActualHistoryRealCube432 (0:HistMomentum):=by
  intro i
  simp [Real.pi_pos]

private theorem oldPrincipalScalarAnalytic432
    (steps:List ActualOrdinaryHistoryStep)(hκ:∀s∈steps,0<s.κ)
    (p:HistMomentum)(hp:ActualHistoryRealCube432 p):
    AnalyticAt ℂ (actualRegularHscalar (actualOldDiagonalHistory432 steps)) p:=by
  let S:=actualOldDiagonalHistory432 steps
  have hPr:=actualOldHistoryPrincipalSafe432 steps
  have hPos:=actualOldHistoryPositiveSplit432 steps hκ
  have hAn:=actualOldHistoryAnalyticRealCube432 steps
  have a:=hPr p hp
  have b:=hPr (-p) (actualHistoryRealCubeNeg432 p hp)
  exact actualRegularHistoryHscalarAnalyticAt432 S p (hAn p hp)
    (hAn (-p) (actualHistoryRealCubeNeg432 p hp)) (mul_ne_zero a.1 b.1) a.2.1
    (fun i=>actualHistPosNonzero432 (actualHistoryGhatPositive432 S p (hPos p hp) i))

theorem actualOriginalPrincipalA0Analytic432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hκ:∀s∈steps,0<s.κ)(hκ':0<step.κ):
    AnalyticAt ℂ (actualA0PrincipalSymbol (actualOldDiagonalHistory432 steps) step) 0:=by
  let l:=histPrincipalAlias step.L step.hL
  have h:=actualFlagshipBareA0RealAliasAnalytic432 steps step hκ hκ' 0 oldPrincipalRealZeroCube432 l
  change AnalyticAt ℂ (fun q=>actualRegularA0Alias (actualOrdinaryBareDiagonalHistory432 steps) step q l) 0 at h
  simpa only [actualRegularA0Alias,l,if_pos rfl,if_true,←actualOldHistorySourceEqual432] using h

theorem actualOriginalPrincipalTAnalytic432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,1<s.L)(hκ:∀s∈steps,0<s.κ)(hκ':0<step.κ):
    AnalyticAt ℂ (actualTPrincipalSymbol (actualOldDiagonalHistory432 steps) step) 0:=by
  let S:=actualOldDiagonalHistory432 steps
  let O:=actualOrdinaryPoleStep S step
  have hp:=oldPrincipalRealZeroCube432
  have hNorm:=actualOldHistoryNormalized432 steps
  have hPole:ActualHistoryRealPoleSafe432 S:=by
    change ActualHistoryRealPoleSafe432 (actualOldDiagonalHistory432 steps)
    rw [actualOldHistorySourceEqual432]
    exact actualA0FoldRealPoleSafe432 steps _ actualOrdinaryBareRealPoleSafe432
  have hAn:=actualOldHistoryAnalyticRealCube432 steps
  have hκO:∀s∈steps++[step],0<s.κ:=by
    intro s hs
    rcases List.mem_append.mp hs with hs|hs
    · exact hκ s hs
    · have he:s=step:=by simpa using hs
      simpa [he] using hκ'
  have hO:actualOldDiagonalHistory432 (steps++[step])=O:=by
    simp [O,S,actualOldDiagonalHistory432,List.foldl_append]
  have hho:AnalyticAt ℂ (actualRegularHscalar O) 0:=by
    rw [←hO]
    exact oldPrincipalScalarAnalytic432 _ hκO _ hp
  have hG:∀i,O.Ghat 0 i≠0:=by
    intro i
    have h:=actualOrdinaryPoleNormalized S step hNorm
    simp [ActualDiagonalPoleSplit.Ghat,O,h.hs,h.ha i]
  have hScale:histScale step.L 0=0:=by funext i; simp [histScale]
  have hF:∀I,histF2Entry step (histScale step.L 0) I≠0:=by
    intro I
    rw [hScale]
    have he:histF2Entry step 0 I=(step.L:ℂ)^2:=by
      simp [histF2Entry,histLocalBoxPower,histBox_zero step.L step.hL,histLine_zero,Finset.prod_const,I.property]
    rw [he]
    exact pow_ne_zero _ (by exact_mod_cast step.hL.ne')
  exact actualHistCorrectedTPrincipalAnalyticAt432 S step 0
    (hAn _ (actualHistoryRealCubeScale432 step.L step.hL 0 hp))
    (fun l _=>hAn _ (actualHistoryAliasRealCube432 step.L step.hL 0 hp l))
    (fun l hl=>hPole _ (actualHistoryNonprincipalRealPuncture432 step.L step.hL 0 hp l (Finset.mem_erase.mp hl).1))
    (actualOldDiagonalHistoryRegularHAnalyticAtRealCube432 steps hL hκ _ (actualHistoryRealCubeScale432 step.L step.hL 0 hp))
    (oldPrincipalScalarAnalytic432 steps hκ _ (actualHistoryRealCubeScale432 step.L step.hL 0 hp))
    (actualHistPosNonzero432 (actualOldDiagonalHistoryHscalarPositive432 steps hL hκ _ (actualHistoryRealCubeScale432 step.L step.hL 0 hp)))
    hho hG hF

theorem actualOriginalPrincipalA0Normalized432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hκ:∀s∈steps,0<s.κ)(hκ':0<step.κ):
    let F:=fun p=> (step.L:ℂ) • actualA0PrincipalSymbol (actualOldDiagonalHistory432 steps) step p
    AnalyticAt ℂ F 0 ∧ F 0=(1:Matrix (Fin 4) (Fin 4) ℂ) ∧
    ∀p, actualA0PrincipalSymbol (actualOldDiagonalHistory432 steps) step p=(1/(step.L:ℂ)) • F p:=by
  dsimp only
  have hL:(step.L:ℂ)≠0:=by exact_mod_cast step.hL.ne'
  refine ⟨actualHistMatrixSmulAnalyticAt432 _ _ 0 analyticAt_const
    (actualOriginalPrincipalA0Analytic432 steps step hκ hκ'),?_,?_⟩
  · rw [actualA0PrincipalAtZero _ _ (actualOldHistoryNormalized432 steps),smul_smul]
    simp [hL]
  · intro p
    rw [smul_smul]
    simp [hL]

theorem actualOriginalPrincipalTNormalized432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,1<s.L)(hκ:∀s∈steps,0<s.κ)(hκ':0<step.κ):
    let F:=fun p=> (step.L:ℂ)^2 • actualTPrincipalSymbol (actualOldDiagonalHistory432 steps) step p
    AnalyticAt ℂ F 0 ∧ F 0=(1:Matrix (HistFace 2) (HistFace 2) ℂ) ∧
    ∀p, actualTPrincipalSymbol (actualOldDiagonalHistory432 steps) step p=(1/(step.L:ℂ)^2) • F p:=by
  dsimp only
  have hL':(step.L:ℂ)^2≠0:=pow_ne_zero _ (by exact_mod_cast step.hL.ne')
  refine ⟨actualHistMatrixSmulAnalyticAt432 _ _ 0 analyticAt_const
    (actualOriginalPrincipalTAnalytic432 steps step hL hκ hκ'),?_,?_⟩
  · rw [actualTPrincipalAtZero _ _ (actualOldHistoryNormalized432 steps),smul_smul]
    simp [hL']
  · intro p
    rw [smul_smul]
    simp [hL']

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOriginalPrincipalA0Analytic432
#print axioms Step17Source.Occupied.HardTwo.actualOriginalPrincipalTAnalytic432
#print axioms Step17Source.Occupied.HardTwo.actualOriginalPrincipalA0Normalized432
#print axioms Step17Source.Occupied.HardTwo.actualOriginalPrincipalTNormalized432
