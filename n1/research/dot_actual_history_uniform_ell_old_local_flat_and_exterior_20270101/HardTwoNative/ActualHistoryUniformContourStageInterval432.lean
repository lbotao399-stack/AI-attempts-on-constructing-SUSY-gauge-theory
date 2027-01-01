import ActualHistoryUniformModifiedMetric432
import ActualEllContourRealSpectralSafe432

/-! The actual original before-L c_d/spectral contour choice
is a simple numeric condition on the true uniform H constants,
not an independently assumed actual spectrum. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set
open scoped ComplexOrder Matrix Matrix.Norms.Elementwise

def actualHistUniformModifiedInvUpper432 (J:ℕ)(κmin σ:ℝ):ℝ:=
  1+(Fintype.card HistTwo:ℝ)*actualHistUniformModifiedInvEntryConst432 J κmin σ

structure ActualHistUniformRowChoice432 (J:ℕ)(κmin:ℝ)(row:ActualOrdinaryRowConstants):Prop where
  σnonneg:0≤row.σfine
  cdPos:0<row.cdfine
  rootPos:0<row.fineRoot.lower
  rootOrdered:row.fineRoot.lower≤row.fineRoot.upper
  lowerChoice:row.fineRoot.lower≤
    (actualHistUniformModifiedInvUpper432 J κmin row.σfine)⁻¹-row.cdfine
  upperChoice:(actualHistUniformModifiedInvLower432 J κmin)⁻¹≤row.fineRoot.upper

theorem actualHistUniformModifiedInvUpperPositive432 (J:ℕ)(κmin σ:ℝ)
    (hmin:0<κmin)(hσ:0≤σ):
    0<actualHistUniformModifiedInvUpper432 J κmin σ:=by
  have h:=actualHistUniformModifiedInvEntryConstPositive432 J κmin σ hmin hσ
  unfold actualHistUniformModifiedInvUpper432
  positivity

theorem actualHistRealCompactCoordinates432 (p:HistMomentum)
    (hp:p∈actualHistoryRealCompact432 (3*Real.pi/2)):
    (∀i,(p i).im=0)∧∀i,|(p i).re|≤3*Real.pi/2:=by
  obtain ⟨x,hx,rfl⟩:=hp
  exact ⟨fun i=>by simp [actualHistoryRealEmbed432],
    fun i=>by simpa [actualHistoryRealEmbed432] using abs_le.mpr ⟨hx.1 i,hx.2 i⟩⟩

/-- True spectrum of literal Hmod−cd I in the actual physical
real compact cube, derived from numerical before-L choices. -/
theorem actualEllStageRootIntervalFromUniformHistory432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualHistUniformRowChoice432 J κmin row):
    ActualEllStageRootInterval432 steps row:=by
  constructor
  · exact hRow.rootPos
  · exact hRow.rootOrdered
  · intro p hp z hz
    obtain ⟨hr,hx⟩:=actualHistRealCompactCoordinates432 p hp
    let q:=actualHistoryRealCenter432 p
    have hq:=actualHistoryRealCenterFundamental432 p hr hx
    have hL:∀s∈steps,1<s.L:=fun s hs=>by have h:=(actualHistAdmissionWidths432 J steps hA s hs).2.1; omega
    have hκ0:∀s∈steps,0<s.κ:=fun s hs=>hmin.trans_le (hκ s hs)
    have hEq:actualModifiedH (actualDiagonalHistory steps) row.σfine q=
        actualModifiedH (actualDiagonalHistory steps) row.σfine p:=
      actualHistoryRealCenterModifiedH432 steps hL hκ0 row.σfine p hr hx
    have hv:0<actualHistUniformHWidth432 J κmin:=
      (actualDiagonalHistoryUniformHscalarNonzero432 J steps hA hJ κmin hmin hκ).1
    have hqH:q∈actualHistoryComplexBox432 (actualHistUniformHWidth432 J κmin):=by
      intro i
      refine ⟨(hq.2 i).trans_lt (by linarith),?_⟩
      change |(q i).im| < actualHistUniformHWidth432 J κmin
      rw [hq.1 i,abs_zero]
      exact hv
    have hqCube:ActualHistoryRealCube432 q:=fun i=>
      ⟨hq.1 i,(hq.2 i).trans_lt (by linarith [Real.pi_pos])⟩
    let K:=actualModifiedHinv (actualDiagonalHistory steps) row.σfine q
    let lo:=actualHistUniformModifiedInvLower432 J κmin
    let hi:=actualHistUniformModifiedInvUpper432 J κmin row.σfine
    have hK:K.PosDef:=actualModifiedHistoryHinvPosDefReal432 steps hL hκ0 row.σfine hRow.σnonneg q hqCube
    have hKlo:(K-(lo:ℂ) • (1:Matrix HistTwo HistTwo ℂ)).PosSemidef:=
      actualDiagonalHistoryUniformModifiedInvShiftPSD432 J steps hA hJ κmin hmin hκ row.σfine hRow.σnonneg q hqH hq.1
    have hEntry:=actualDiagonalHistoryUniformModifiedInvEntryUpper432 J steps hA hJ κmin hmin hκ row.σfine hRow.σnonneg q hqH
    have hKhi:∀i,hK.1.eigenvalues i≤hi:=by
      intro i
      exact (actualHistPositiveEigenUpperFromEntries432 K hK _
        (actualHistUniformModifiedInvEntryConstPositive432 J κmin row.σfine hmin hRow.σnonneg).le
        (fun j=>hEntry j j) i).trans (by unfold hi actualHistUniformModifiedInvUpper432; linarith)
    have hz':z∈spectrum ℂ (K⁻¹-(row.cdfine:ℂ) • (1:Matrix HistTwo HistTwo ℂ)):=by
      unfold actualEllModifiedDifference432 at hz
      rw [←hEq] at hz
      exact hz
    have hzH:=actualHistSpectrumAddScalar432 K⁻¹ z row.cdfine hz'
    obtain ⟨x,hxlo,hxhi,hze⟩:=actualHistPositiveInverseSpectrumInterval432 K hK lo hi
      (actualHistUniformModifiedInvLowerPositive432 J κmin hmin)
      (actualHistUniformModifiedInvUpperPositive432 J κmin row.σfine hmin hRow.σnonneg)
      hKlo hKhi _ hzH
    refine ⟨x-row.cdfine,?_,?_,?_⟩
    · exact hRow.lowerChoice.trans (by linarith)
    · exact (show x-row.cdfine≤lo⁻¹ by linarith [hRow.cdPos]).trans hRow.upperChoice
    · rw [Complex.ofReal_sub]
      linear_combination hze

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualEllStageRootIntervalFromUniformHistory432
