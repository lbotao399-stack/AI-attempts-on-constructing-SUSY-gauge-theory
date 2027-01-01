import ActualOldRealFundamentalReindex432
import ActualHistoryInverseSpectrum432
import ActualEllContourRealSpectralSafe432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set
open scoped Matrix ComplexOrder
def actualOldEllModifiedDifference432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (p:HistMomentum):Matrix HistTwo HistTwo ℂ:=
  actualModifiedH (actualOldDiagonalHistory432 steps) row.σfine p-(row.cdfine:ℂ) • 1

/-- Exact original actual real spectral choice for the current
positive ell contour. Bounds refer to the literal actual matrix,
not an unrelated Hermitian family or arbitrary native row. -/
structure ActualOldEllStageRootInterval432 (steps:List ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants):Prop where
  lowerPos:0<row.fineRoot.lower
  lowerUpper:row.fineRoot.lower≤row.fineRoot.upper
  spectral:∀p∈actualHistoryRealCompact432 (3*Real.pi/2),
    ∀z∈spectrum ℂ (actualOldEllModifiedDifference432 steps row p),
      ∃x:ℝ,row.fineRoot.lower≤x ∧ x≤row.fineRoot.upper ∧ z=(x:ℂ)

def actualOldHistUniformModifiedInvUpper432 (J:ℕ)(κmin σ:ℝ):ℝ:=
  1+(Fintype.card HistTwo:ℝ)*actualOldHistUniformModifiedInvEntryConst432 J κmin σ

structure ActualOldHistUniformRowChoice432 (J:ℕ)(κmin:ℝ)(row:ActualOrdinaryRowConstants):Prop where
  σnonneg:0≤row.σfine
  cdPos:0<row.cdfine
  rootPos:0<row.fineRoot.lower
  rootOrdered:row.fineRoot.lower≤row.fineRoot.upper
  lowerChoice:row.fineRoot.lower≤
    (actualOldHistUniformModifiedInvUpper432 J κmin row.σfine)⁻¹-row.cdfine
  upperChoice:(actualOldHistUniformModifiedInvLower432 J κmin)⁻¹≤row.fineRoot.upper

theorem actualOldHistUniformModifiedInvUpperPositive432 (J:ℕ)(κmin σ:ℝ)
    (hmin:0<κmin)(hσ:0≤σ):
    0<actualOldHistUniformModifiedInvUpper432 J κmin σ:=by
  have h:=actualOldHistUniformModifiedInvEntryConstPositive432 J κmin σ hmin hσ
  unfold actualOldHistUniformModifiedInvUpper432
  positivity

theorem actualOldHistRealCompactCoordinates432 (p:HistMomentum)
    (hp:p∈actualHistoryRealCompact432 (3*Real.pi/2)):
    (∀i,(p i).im=0)∧∀i,|(p i).re|≤3*Real.pi/2:=by
  obtain ⟨x,hx,rfl⟩:=hp
  exact ⟨fun i=>by simp [actualHistoryRealEmbed432],
    fun i=>by simpa [actualHistoryRealEmbed432] using abs_le.mpr ⟨hx.1 i,hx.2 i⟩⟩

/-- True spectrum of literal Hmod−cd I in the actual physical
real compact cube, derived from numerical before-L choices. -/
theorem actualOldEllStageRootIntervalFromUniformHistory432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row):
    ActualOldEllStageRootInterval432 steps row:=by
  constructor
  · exact hRow.rootPos
  · exact hRow.rootOrdered
  · intro p hp z hz
    obtain ⟨hr,hx⟩:=actualOldHistRealCompactCoordinates432 p hp
    let q:=actualHistoryRealCenter432 p
    have hq:=actualHistoryRealCenterFundamental432 p hr hx
    have hL:∀s∈steps,1<s.L:=fun s hs=>by have h:=(actualHistAdmissionWidths432 J steps hA s hs).2.1; omega
    have hκ0:∀s∈steps,0<s.κ:=fun s hs=>hmin.trans_le (hκ s hs)
    have hEq:actualModifiedH (actualOldDiagonalHistory432 steps) row.σfine q=
        actualModifiedH (actualOldDiagonalHistory432 steps) row.σfine p:=
      actualOldHistoryRealCenterModifiedH432 steps hL hκ0 row.σfine p hr hx
    have hv:0<actualOldHistUniformHWidth432 J κmin:=
      (actualOldDiagonalHistoryUniformHscalarNonzero432 J steps hA hJ κmin hmin hκ).1
    have hqH:q∈actualHistoryComplexBox432 (actualOldHistUniformHWidth432 J κmin):=by
      intro i
      exact ⟨(hq.2 i).trans_lt (by linarith),by change |(q i).im| < _; rw [hq.1 i,abs_zero]; exact hv⟩
    have hqCube:ActualHistoryRealCube432 q:=fun i=>
      ⟨hq.1 i,(hq.2 i).trans_lt (by linarith [Real.pi_pos])⟩
    let K:=actualModifiedHinv (actualOldDiagonalHistory432 steps) row.σfine q
    let lo:=actualOldHistUniformModifiedInvLower432 J κmin
    let hi:=actualOldHistUniformModifiedInvUpper432 J κmin row.σfine
    have hK:K.PosDef:=actualOldModifiedHistoryHinvPosDefReal432 steps hL hκ0 row.σfine hRow.σnonneg q hqCube
    have hKlo:(K-(lo:ℂ) • (1:Matrix HistTwo HistTwo ℂ)).PosSemidef:=
      actualOldDiagonalHistoryUniformModifiedInvShiftPSD432 J steps hA hJ κmin hmin hκ row.σfine hRow.σnonneg q hqH hq.1
    have hEntry:=actualOldDiagonalHistoryUniformModifiedInvEntryUpper432 J steps hA hJ κmin hmin hκ row.σfine hRow.σnonneg q hqH
    have hKhi:∀i,hK.1.eigenvalues i≤hi:=by
      intro i
      exact (actualHistPositiveEigenUpperFromEntries432 K hK _
        (actualOldHistUniformModifiedInvEntryConstPositive432 J κmin row.σfine hmin hRow.σnonneg).le
        (fun j=>hEntry j j) i).trans (by unfold hi actualOldHistUniformModifiedInvUpper432; linarith)
    have hz':z∈spectrum ℂ (K⁻¹-(row.cdfine:ℂ) • (1:Matrix HistTwo HistTwo ℂ)):=by
      unfold actualOldEllModifiedDifference432 at hz
      rw [←hEq] at hz
      exact hz
    have hzH:=actualHistSpectrumAddScalar432 K⁻¹ z row.cdfine hz'
    obtain ⟨x,hxlo,hxhi,hze⟩:=actualHistPositiveInverseSpectrumInterval432 K hK lo hi
      (actualOldHistUniformModifiedInvLowerPositive432 J κmin hmin)
      (actualOldHistUniformModifiedInvUpperPositive432 J κmin row.σfine hmin hRow.σnonneg)
      hKlo hKhi _ hzH
    refine ⟨x-row.cdfine,?_,?_,?_⟩
    · exact hRow.lowerChoice.trans (by linarith)
    · exact (show x-row.cdfine≤lo⁻¹ by linarith [hRow.cdPos]).trans hRow.upperChoice
    · rw [Complex.ofReal_sub]
      linear_combination hze


end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldEllStageRootIntervalFromUniformHistory432
