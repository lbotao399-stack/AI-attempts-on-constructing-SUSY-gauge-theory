import ActualOrdinaryBareUniformModifiedMetric432
import ActualHistoryUniformContourStageInterval432

/-! Actual bare ordinary positive modified metric and explicit
before-L stage spectral interval, using true actual local real
seam reindex inside enlarged physical cube. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set
open scoped BigOperators Matrix ComplexOrder MatrixOrder

theorem actualBareHistoryPartialCenterHSeam432 (steps:List ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,1<s.L)(hκ:∀s∈steps,0<s.κ)
    (S:Finset (Fin 4))(p:HistMomentum)(hr:∀i,(p i).im=0)(hx:∀i,|(p i).re|≤3*Real.pi/2):
    actualRegularHsymbol (actualOrdinaryBareDiagonalHistory432 steps) (actualHistoryPartialRealCenter432 S p)=
      actualRegularHsymbol (actualOrdinaryBareDiagonalHistory432 steps) p:=by
  classical
  induction S using Finset.induction_on with
  | empty=>rfl
  | @insert i S hi ih=>
    let q:=actualHistoryPartialRealCenter432 S p
    let q':=actualHistoryPartialRealCenter432 (insert i S) p
    have hq:=actualHistoryPartialRealCenterRealCube432 S p hr hx
    have hq':=actualHistoryPartialRealCenterRealCube432 (insert i S) p hr hx
    change actualRegularHsymbol (actualOrdinaryBareDiagonalHistory432 steps) q' = _
    apply Eq.trans _ ih
    by_cases h:Real.pi<(p i).re
    · have he:actualHistoryMomentumTranslate432 q' (Pi.single i 1)=q:=by
        funext j
        by_cases hj:j=i
        · subst j
          simp [q,q',actualHistoryPartialRealCenter432,actualHistRealCentered432,h,hi,
            actualHistoryMomentumTranslate432,Pi.single_apply]
        · simp [q,q',actualHistoryPartialRealCenter432,hj,actualHistoryMomentumTranslate432,Pi.single_apply]
      have hh:=actualOrdinaryBareRealMetricSeam432 steps hL hκ q' i hq' (he.symm ▸ hq)
      rw [he] at hh
      exact hh.symm
    · by_cases h':(p i).re< -Real.pi
      · have he:actualHistoryMomentumTranslate432 q (Pi.single i 1)=q':=by
          funext j
          by_cases hj:j=i
          · subst j
            simp [q,q',actualHistoryPartialRealCenter432,actualHistRealCentered432,h,h',hi,
              actualHistoryMomentumTranslate432,Pi.single_apply]
          · simp [q,q',actualHistoryPartialRealCenter432,hj,actualHistoryMomentumTranslate432,Pi.single_apply]
        have hh:=actualOrdinaryBareRealMetricSeam432 steps hL hκ q i hq (he.symm ▸ hq')
        rw [he] at hh
        exact hh
      · have he:q'=q:=by
          funext j
          by_cases hj:j=i
          · subst j; simp [q,q',actualHistoryPartialRealCenter432,actualHistRealCentered432,h,h',hi]
          · simp [q,q',actualHistoryPartialRealCenter432,hj]
        rw [he]

theorem actualBareHistoryRealCenterH432 (steps:List ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,1<s.L)(hκ:∀s∈steps,0<s.κ)
    (p:HistMomentum)(hr:∀i,(p i).im=0)(hx:∀i,|(p i).re|≤3*Real.pi/2):
    actualRegularHsymbol (actualOrdinaryBareDiagonalHistory432 steps) (actualHistoryRealCenter432 p)=
      actualRegularHsymbol (actualOrdinaryBareDiagonalHistory432 steps) p:=
  actualBareHistoryPartialCenterHSeam432 steps hL hκ Finset.univ p hr hx

theorem actualBareHistoryRealCenterModifiedH432 (steps:List ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,1<s.L)(hκ:∀s∈steps,0<s.κ)(σ:ℝ)
    (p:HistMomentum)(hr:∀i,(p i).im=0)(hx:∀i,|(p i).re|≤3*Real.pi/2):
    actualModifiedH (actualOrdinaryBareDiagonalHistory432 steps) σ (actualHistoryRealCenter432 p)=
      actualModifiedH (actualOrdinaryBareDiagonalHistory432 steps) σ p:=by
  unfold actualModifiedH actualModifiedHinv
  rw [actualBareHistoryRealCenterH432 steps hL hκ p hr hx,
    actualHistoryRealCenterTranslate432 p,actualHistDnextPeriod432,actualHistDnextStarPeriod432]

def actualBareEllModifiedDifference432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (p:HistMomentum):Matrix HistTwo HistTwo ℂ:=
  actualModifiedH (actualOrdinaryBareDiagonalHistory432 steps) row.σfine p-(row.cdfine:ℂ) • 1

/-- Exact original actual real spectral choice for the current
positive ell contour. Bounds refer to the literal actual matrix,
not an unrelated Hermitian family or arbitrary native row. -/
structure ActualBareEllStageRootInterval432 (steps:List ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants):Prop where
  lowerPos:0<row.fineRoot.lower
  lowerUpper:row.fineRoot.lower≤row.fineRoot.upper
  spectral:∀p∈actualHistoryRealCompact432 (3*Real.pi/2),
    ∀z∈spectrum ℂ (actualBareEllModifiedDifference432 steps row p),
      ∃x:ℝ,row.fineRoot.lower≤x ∧ x≤row.fineRoot.upper ∧ z=(x:ℂ)

def actualBareUniformModifiedInvUpper432 (J:ℕ)(κmin σ:ℝ):ℝ:=
  1+(Fintype.card HistTwo:ℝ)*actualBareUniformModifiedInvEntryConst432 J κmin σ

structure ActualBareUniformRowChoice432 (J:ℕ)(κmin:ℝ)(row:ActualOrdinaryRowConstants):Prop where
  σnonneg:0≤row.σfine
  cdPos:0<row.cdfine
  rootPos:0<row.fineRoot.lower
  rootOrdered:row.fineRoot.lower≤row.fineRoot.upper
  lowerChoice:row.fineRoot.lower≤
    (actualBareUniformModifiedInvUpper432 J κmin row.σfine)⁻¹-row.cdfine
  upperChoice:(actualBareUniformModifiedInvLower432 J κmin)⁻¹≤row.fineRoot.upper

theorem actualBareUniformModifiedInvUpperPositive432 (J:ℕ)(κmin σ:ℝ)
    (hmin:0<κmin)(hσ:0≤σ):
    0<actualBareUniformModifiedInvUpper432 J κmin σ:=by
  have h:=actualBareUniformModifiedInvEntryConstPositive432 J κmin σ hmin hσ
  unfold actualBareUniformModifiedInvUpper432
  positivity

/-- True spectrum of literal Hmod−cd I in the actual physical
real compact cube, derived from numerical before-L choices. -/
theorem actualBareEllStageRootIntervalFromUniformHistory432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualBareUniformRowChoice432 J κmin row):
    ActualBareEllStageRootInterval432 steps row:=by
  constructor
  · exact hRow.rootPos
  · exact hRow.rootOrdered
  · intro p hp z hz
    obtain ⟨hr,hx⟩:=actualHistRealCompactCoordinates432 p hp
    let q:=actualHistoryRealCenter432 p
    have hq:=actualHistoryRealCenterFundamental432 p hr hx
    have hL:∀s∈steps,1<s.L:=fun s hs=>by have h:=(actualHistAdmissionWidths432 J steps hA s hs).2.1; omega
    have hκ0:∀s∈steps,0<s.κ:=fun s hs=>hmin.trans_le (hκ s hs)
    have hEq:actualModifiedH (actualOrdinaryBareDiagonalHistory432 steps) row.σfine q=
        actualModifiedH (actualOrdinaryBareDiagonalHistory432 steps) row.σfine p:=
      actualBareHistoryRealCenterModifiedH432 steps hL hκ0 row.σfine p hr hx
    have hv:0<actualBareUniformHWidth432 J κmin:=
      (actualOrdinaryBareUniformHscalarNonzero432 J steps hA hJ κmin hmin hκ).1
    have hqH:q∈actualHistoryComplexBox432 (actualBareUniformHWidth432 J κmin):=by
      intro i
      exact ⟨(hq.2 i).trans_lt (by linarith),by simp [hq.1 i,hv]⟩
    have hqCube:ActualHistoryRealCube432 q:=fun i=>
      ⟨hq.1 i,(hq.2 i).trans_lt (by linarith [Real.pi_pos])⟩
    let K:=actualModifiedHinv (actualOrdinaryBareDiagonalHistory432 steps) row.σfine q
    let lo:=actualBareUniformModifiedInvLower432 J κmin
    let hi:=actualBareUniformModifiedInvUpper432 J κmin row.σfine
    have hK:K.PosDef:=actualBareModifiedHistoryHinvPosDefReal432 steps hL hκ0 row.σfine hRow.σnonneg q hqCube
    have hKlo:(K-(lo:ℂ) • (1:Matrix HistTwo HistTwo ℂ)).PosSemidef:=
      actualOrdinaryBareUniformModifiedInvShiftPSD432 J steps hA hJ κmin hmin hκ row.σfine hRow.σnonneg q hqH hq.1
    have hEntry:=actualOrdinaryBareUniformModifiedInvEntryUpper432 J steps hA hJ κmin hmin hκ row.σfine hRow.σnonneg q hqH
    have hKhi:∀i,hK.1.eigenvalues i≤hi:=by
      intro i
      exact (actualHistPositiveEigenUpperFromEntries432 K hK _
        (actualBareUniformModifiedInvEntryConstPositive432 J κmin row.σfine hmin hRow.σnonneg).le
        (fun j=>hEntry j j) i).trans (by unfold hi actualBareUniformModifiedInvUpper432; linarith)
    have hz':z∈spectrum ℂ (K⁻¹-(row.cdfine:ℂ) • (1:Matrix HistTwo HistTwo ℂ)):=by
      unfold actualBareEllModifiedDifference432 at hz
      rw [←hEq] at hz
      exact hz
    have hzH:=actualHistSpectrumAddScalar432 K⁻¹ z row.cdfine hz'
    obtain ⟨x,hxlo,hxhi,hze⟩:=actualHistPositiveInverseSpectrumInterval432 K hK lo hi
      (actualBareUniformModifiedInvLowerPositive432 J κmin hmin)
      (actualBareUniformModifiedInvUpperPositive432 J κmin row.σfine hmin hRow.σnonneg)
      hKlo hKhi _ hzH
    refine ⟨x-row.cdfine,?_,?_,?_⟩
    · exact hRow.lowerChoice.trans (by linarith)
    · exact (show x-row.cdfine≤lo⁻¹ by linarith [hRow.cdPos]).trans hRow.upperChoice
    · rw [Complex.ofReal_sub]
      linear_combination hze

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualBareEllStageRootIntervalFromUniformHistory432
