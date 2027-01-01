import ActualOldNativeFstarSignedComplexBox432

/-! Actual old Fstar signed covariance on the genuine uniform
complex domain, no free hCov callback. The real section is the
literal native corrected history T/Fstar source. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix Matrix.Norms.Elementwise

theorem actualOldNativeFstarUniformSigned432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin σ σ' γ3:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hσ:0≤σ)(hσ':0≤σ')(C:ActualRootBounds)
    (w:ℝ)(hw:0<w)(hwu:w≤actualOldNativeFstarUniformWidth432 J step.J κmin σ σ')
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 w)(h:HistSignedCoord):
    let F:=actualOrdinaryFstar (actualOldDiagonalHistory432 steps) step
      (actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ3 C)
    (histCohomologicalAction 2 h p)⁻¹*F (histSignedMomentum h p)*
      histCohomologicalAction 2 h p=F p:=by
  let S:=actualOldDiagonalHistory432 steps
  let row:=actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ3 C
  have hwT:w≤actualOldNativeTUniformWidth432 J step.J κmin:=hwu.trans (min_le_left _ _)
  have hw0:w≤1/100:=hwT.trans (min_le_left _ _)
  have hLo:∀s∈steps,1<s.L:=by
    intro s hs
    have hh:=(actualHistAdmissionWidths432 J steps hA s hs).2.1
    omega
  have hκo:∀s∈steps,0<s.κ:=fun s hs=>hmin.trans_le (hκ s hs)
  have hOdds:∀s∈steps,s.L%2=1:=fun s hs=>(actualHistAdmissionWidths432 J steps hA s hs).1
  apply actualOldNativeFstarSignedComplexBox432 S step row w hw
  · intro q hq
    exact actualOldNativeFstarUniformAnalytic432 J steps step hA hJ hOdd hL hK hJK hKJ
      κmin σ σ' γ3 hmin hκ hκs hσ hσ' C w hw hwu q hq
  · intro q hq hRe η
    have hCube:ActualHistoryRealCube432 q:=fun i=>⟨hRe i,(hq i).1.trans (by linarith [Real.pi_gt_three])⟩
    exact actualOldSignedBareFstarReal432 steps step row η hLo hκo hOdds
      (by omega) (hmin.trans_le hκs) hOdd (by omega) hσ' q hCube
  · exact hp

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeFstarUniformSigned432
