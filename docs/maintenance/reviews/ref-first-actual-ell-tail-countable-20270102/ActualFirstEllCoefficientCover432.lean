import Step05ActualFirstRawTopWilsonC3C4Initializer432
import ActualHistoryUniformEllTube432
import ActualHistoryUniformRowChoiceProducer432
import ActualFlagshipBareEllCoverFourier432
import ActualOrdinaryBareUniformRowChoice432

/-! Exact raw top [] and hard2+first soft [step] outgoing symbol
rebindings, with literal stored positive before-L row constants.
No outgoing bare [] substitute or independent next row refit. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851

def actualFirstOutgoingEllRow432(s:ActualFirstSoftConstants):ActualOrdinaryRowConstants:=
  ⟨s.σout,s.σout,s.cdout,s.cdout,s.γ3,s.outRoot,s.outRoot,s.complementRoot⟩

theorem actualFirstOutgoingEllSymbolEq432(s:ActualFirstSoftConstants)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum):
    actualEllSymbol (actualDiagonalHistory [step])
      (actualFirstOutgoingEllRow432 s).σfine
      (actualFirstOutgoingEllRow432 s).cdfine
      (actualFirstOutgoingEllRow432 s).fineRoot p =
      actualEllSymbol (actualOrdinaryPoleStep actualHardTwoPoleSplit step)
        s.σout s.cdout s.outRoot p:=rfl

theorem actualFirstOutgoingEllRowChoice432(J:ℕ)(κmin:ℝ)(s:ActualFirstSoftConstants)
    (hmin:0<κmin)(hσ:0≤s.σout)
    (hcd:s.cdout=actualHistStageCd432 J κmin s.σout)
    (hroot:s.outRoot=actualHistStageRootBounds432 J κmin s.σout):
    ActualHistUniformRowChoice432 J κmin (actualFirstOutgoingEllRow432 s):=by
  have h:=actualHistAdjacentRowFineChoice432 J J κmin s.σout s.σout s.γ3 s.complementRoot hmin hσ
  have he:actualFirstOutgoingEllRow432 s=
      actualHistAdjacentRowConstants432 J J κmin s.σout s.σout s.γ3 s.complementRoot:=by
    simp [actualFirstOutgoingEllRow432,actualHistAdjacentRowConstants432,hcd,hroot]
  rw [he]
  exact h

theorem actualFirstRawEllRowChoice432(J:ℕ)(κmin:ℝ)(c:ActualHardRowConstants)(γ3:ℝ)
    (hmin:0<κmin)(hσ:0≤c.σfine)
    (hcd:c.cdfine=actualBareStageCd432 J κmin c.σfine)
    (hroot:c.fineRoot=actualBareStageRootBounds432 J κmin c.σfine):
    ActualBareUniformRowChoice432 J κmin (actualFirstRawTopRow432 c γ3):=by
  have h:=actualBareAdjacentRowFineChoice432 J J κmin c.σfine c.σhard γ3 c.lambdaRoot hmin hσ
  refine ⟨hσ,?_,?_,?_,?_,?_⟩
  · simpa [actualFirstRawTopRow432,actualBareAdjacentRowConstants432,hcd] using h.cdPos
  · simpa [actualFirstRawTopRow432,actualBareAdjacentRowConstants432,hroot] using h.rootPos
  · simpa [actualFirstRawTopRow432,actualBareAdjacentRowConstants432,hroot] using h.rootOrdered
  · simpa [actualFirstRawTopRow432,actualBareAdjacentRowConstants432,hcd,hroot] using h.lowerChoice
  · simpa [actualFirstRawTopRow432,actualBareAdjacentRowConstants432,hroot] using h.upperChoice

theorem actualFirstRawEllLiteralAbsCover432(J:ℕ)(hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)
    (hA:ActualHistUniformAdmission432 J [])
    (c:ActualHardRowConstants)(γ3:ℝ)
    (hRow:ActualBareUniformRowChoice432 J κmin (actualFirstRawTopRow432 c γ3))
    (a b:HistTwo):
    Summable (fun z:LiftVector=>|actualPhysicalFourierCoefficient
      (restrictActualRealMomentum (actualHardFineEllPhysical c)) z a b|):=by
  have h:=actualFlagshipBareEllCoverAbsFromHistory432 J [] hA hJ κmin hmin
    (by simp) (actualFirstRawTopRow432 c γ3) hRow a b
  simpa only [actualFirstRawTopEllCoeffEq432] using h

theorem actualFirstOutgoingEllLiteralAbsCover432(J:ℕ)(hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)
    (step:ActualOrdinaryHistoryStep)(hκ:κmin≤step.κ)
    (hA:ActualHistUniformAdmission432 J [step])(s:ActualFirstSoftConstants)
    (hRow:ActualHistUniformRowChoice432 J κmin (actualFirstOutgoingEllRow432 s))
    (a b:HistTwo):
    Summable (fun z:LiftVector=>|actualPhysicalFourierCoefficient
      (restrictActualRealMomentum (actualEllSymbol
        (actualOrdinaryPoleStep actualHardTwoPoleSplit step) s.σout s.cdout s.outRoot)) z a b|):=by
  have h:=actualDiagonalHistoryUniformEllCoverAbs432 J [step] hA hJ κmin hmin
    (by simpa using hκ) (actualFirstOutgoingEllRow432 s) hRow a b
  exact h

/-- Actual outgoing fixed before-L coefficient decay, not just
unweighted summability. This uses the existing complete four-axis
physical contour shift on this literal outgoing row. -/
theorem actualFirstOutgoingEllLiteralDecay432(J:ℕ)(hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)
    (step:ActualOrdinaryHistoryStep)(hκ:κmin≤step.κ)
    (hA:ActualHistUniformAdmission432 J [step])(s:ActualFirstSoftConstants)
    (hRow:ActualHistUniformRowChoice432 J κmin (actualFirstOutgoingEllRow432 s)):
    ∃η C:ℝ,0<η∧0≤C∧∀z:LiftVector,∀a b:HistTwo,
      |actualPhysicalFourierCoefficient (restrictActualRealMomentum (actualEllSymbol
        (actualOrdinaryPoleStep actualHardTwoPoleSplit step) s.σout s.cdout s.outRoot)) z a b|≤
          C*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)):=by
  let row:=actualFirstOutgoingEllRow432 s
  let η:=actualHistUniformEllHeight432 J κmin row
  let w:=actualHistUniformContourWidth432 J κmin row
  let C:=actualHistUniformEllCap432 J κmin row
  obtain ⟨hη,hw,hC,hper,hAnalytic⟩:=actualDiagonalHistoryUniformEllTube432 J [step] hA hJ
    κmin hmin (by simpa using hκ) row hRow
  have hShift:=actualOrdinaryEllShiftFromActualAnalytic432 [step] row η hper
    (actualEllPhysicalSlicesFromTube432 [step] row η w C hη.le hw hAnalytic)
    (actualEllPartialIntegrableFromTube432 [step] row η w C hη.le hw hAnalytic)
  have hB:ActualOrdinaryEllShiftEntryBound432 [step] row η C:=by
    intro z a b p hp
    rw [←actualEllPartialFullPoint432 η z p]
    exact hAnalytic.2 _ (actualEllPartialPointTube432 η w hη.le hw z Finset.univ p hp) a b
  exact ⟨η,C,hη,hC,fun z a b=>actualOrdinaryEllDecayFromShift432 [step] row η C hC hShift hB z a b⟩

/-- True fixed before-L raw Wilson coefficient strip decay on the
same actual hard fine symbol, via original bare [] rebind. -/
theorem actualFirstRawEllLiteralDecay432(J:ℕ)(hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)
    (hA:ActualHistUniformAdmission432 J [])
    (c:ActualHardRowConstants)(γ3:ℝ)
    (hRow:ActualBareUniformRowChoice432 J κmin (actualFirstRawTopRow432 c γ3)):
    ∃η C:ℝ,0<η∧0≤C∧∀z:LiftVector,∀a b:HistTwo,
      |actualPhysicalFourierCoefficient (restrictActualRealMomentum
        (actualHardFineEllPhysical c)) z a b|≤
        C*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)):=by
  let row:=actualFirstRawTopRow432 c γ3
  let w:=actualBareUniformContourWidth432 J κmin row
  let C:=actualBareUniformEllCap432 J κmin row
  obtain ⟨hw,hD,hB,hS⟩:=actualBareEllScalarUniformTube432 J [] hA hJ κmin
    hmin (by simp) row hRow (Classical.arbitrary HistTwo) (Classical.arbitrary HistTwo)
  have h0:(0:HistMomentum)∈actualHistoryComplexBox432 w:=by
    intro i; simp [w,hw];linarith [Real.pi_pos]
  have hC:0≤C:=(norm_nonneg _).trans (hB 0 h0)
  refine ⟨w/2,C,by positivity,hC,?_⟩
  intro z a b
  obtain ⟨_,hDa,hBa,hSa⟩:=actualBareEllScalarUniformTube432 J [] hA hJ κmin
    hmin (by simp) row hRow a b
  have h:=actualPhysicalScalarDecayFromBox432 (actualBareEllScalar432 [] row a b)
    (w/2) w C (by positivity) (by linarith) hC hDa hSa hBa z
  change |(actualPhysicalScalarComplexCoeff432
    (actualBareEllPhysicalScalar432 [] row a b) z).re|≤_ at h
  simpa only [actualBareEllPhysicalScalarCoeff432,actualFirstRawTopEllCoeffEq432] using h


end Step17Source.Occupied.Marked
