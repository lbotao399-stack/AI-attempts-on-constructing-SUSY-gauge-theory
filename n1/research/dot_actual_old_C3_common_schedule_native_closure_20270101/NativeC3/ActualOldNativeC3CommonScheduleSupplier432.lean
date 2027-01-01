import ActualOldNativeC3ScheduledPositive432
import ActualOldNativeC3CommonBlockBeforeL432
import ActualOldNativeDivUniformDenomInvBound432
import ActualOldNativeC3UniformLiteralFactor432
import ActualOldNativeC3UniformCell432

/-! Closed before-L numerical supplier for every actual admitted
old ordinary history in a fixed current-order roster, one common
odd L across the whole chronology. The universal divisor cap is
proved rather than supplied. Literal original C3 factor and contour
Gram on the physical real fundamental cube. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set MeasureTheory
open scoped Matrix BigOperators Matrix.Norms.Elementwise

theorem actualOldNativeC3CommonScheduleSupplier432
    (Jmax L0:ℕ)(κmin:ℝ)(hmin:0<κmin):
    ∃D:ℝ,0<D∧∃L:ℕ,L%2=1∧3≤L∧L0≤L∧
      ∀(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep),
        J≤Jmax→ActualHistUniformAdmission432 J steps→1≤J→step.L=L→
        4≤step.J→step.J≤J→J≤step.J+1→
        (∀s∈steps,κmin≤s.κ)→κmin≤step.κ→
        let S:=actualOldDiagonalHistory432 steps
        let row:=actualOldNativeC3CompleteScheduledRow432 J step.J κmin D
        ∀p:HistMomentum,(∀i,(p i).im=0∧|(p i).re|≤Real.pi)→
          0<row.complementRoot.lower∧
          histDnextStar 2 p*actualOrdinaryC3 S step row p*histDnext 2 p=actualOrdinaryFstar S step row p∧
          (actualOrdinaryC3root S step row p)ᴴ*actualOrdinaryC3root S step row p=actualOrdinaryC3 S step row p:=by
  obtain ⟨D,hD,hDen⟩:=actualOldNativeDivUniformDenomInvBound432
  obtain ⟨L,hOdd,hL,hL0,hThreshold⟩:=actualOldNativeC3CommonBlockOddExists432 Jmax κmin D L0
  refine ⟨D,hD,L,hOdd,hL,hL0,?_⟩
  intro J steps step hJmax hA hJ hStepL hK hJK hKJ hκ hκs
  let S:=actualOldDiagonalHistory432 steps
  let row:=actualOldNativeC3CompleteScheduledRow432 J step.J κmin D
  change ∀p:HistMomentum,(∀i,(p i).im=0∧|(p i).re|≤Real.pi)→
    0<row.complementRoot.lower∧
    histDnextStar 2 p*actualOrdinaryC3 S step row p*histDnext 2 p=actualOrdinaryFstar S step row p∧
    (actualOrdinaryC3root S step row p)ᴴ*actualOrdinaryC3root S step row p=actualOrdinaryC3 S step row p
  have hOdd':step.L%2=1:=by rw [hStepL];exact hOdd
  have hL':3≤step.L:=by rw [hStepL];exact hL
  have hBlock:actualOldNativeC3BlockSquareThreshold432 J κmin D≤(step.L:ℝ)^2:=by
    rw [hStepL];exact hThreshold J hJmax
  intro p hp
  have hPos:=actualOldNativeC3ScheduledPositive432 J steps step hA hJ hOdd' hL' hK hJK hKJ
    κmin hmin hκ hκs D hD.le hDen hBlock p hp
  let σ:=actualOldNativeC3StageSigma432 J κmin D
  let σ':=actualOldNativeC3StageSigma432 step.J κmin D
  have hσ:0≤σ:=(actualOldNativeC3StageSigmaPositive432 J κmin D).le
  have hσ':0≤σ':=(actualOldNativeC3StageSigmaPositive432 step.J κmin D).le
  let w:=actualOldNativeFstarUniformWidth432 J step.J κmin σ σ'
  have hw:0<w:=(actualOldNativeC3UniformCell432 J steps step hA hJ hOdd' hL' hK hJK hKJ
    κmin σ σ' row.γ3 hmin hκ hκs hσ hσ' row.complementRoot).1
  have hpw:p∈actualHistoryComplexBox432 w:=fun i=>⟨(hp i).2.trans_lt (by linarith),by simp [(hp i).1,hw]⟩
  have hF:=actualOldNativeC3UniformLiteralFactor432 J steps step hA hJ hOdd' hL' hK hJK hKJ
    κmin σ σ' row.γ3 hmin hκ hκs hσ hσ' row.complementRoot p hpw
  exact ⟨hPos.1,hF,hPos.2.2.2⟩

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeC3CommonScheduleSupplier432
