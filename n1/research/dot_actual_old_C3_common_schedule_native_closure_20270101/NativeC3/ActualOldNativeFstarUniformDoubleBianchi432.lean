import ActualOldNativeFstarComplexClosureBox432
import ActualOldNativeFstarUniformWidthPositive432
import ActualOldBareCorrectedDefectClosureUnified432

/-! Direct positive before-L actual old Fstar complex box with
actual real closure imported from the corrected physical T
transfer/metric calculation. The literal double lift is the
original histDoubleBianchiLift, not a new symbol. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix Matrix.Norms.Elementwise

theorem actualOldNativeFstarUniformDoubleBianchi432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin σ σ' γ3:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hσ:0≤σ)(hσ':0≤σ')(C:ActualRootBounds):
    let F:=actualOrdinaryFstar (actualOldDiagonalHistory432 steps) step
      (actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ3 C)
    let w:=actualOldNativeFstarUniformWidth432 J step.J κmin σ σ'
    0<w ∧ w<Real.pi ∧
    (∀p∈actualHistoryComplexBox432 w, F p*histD1 p=0 ∧ histD1star p*F p=0) ∧
    (∀I K,AnalyticOnNhd ℂ (fun p=>histDoubleBianchiLift F p I K) (actualHistoryComplexBox432 w)) ∧
    ∀p∈actualHistoryComplexBox432 w,
      histDnextStar 2 p*histDoubleBianchiLift F p*histDnext 2 p=F p:=by
  let K:=step.J
  let row:=actualOldHistAdjacentRowConstants432 J K κmin σ σ' γ3 C
  let S:=actualOldDiagonalHistory432 steps
  let F:=actualOrdinaryFstar S step row
  let w:=actualOldNativeFstarUniformWidth432 J K κmin σ σ'
  have hw:0<w:=actualOldNativeFstarUniformWidthPositive432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin σ σ' hmin hκ hκs hσ hσ'
  have hwT:w≤actualOldNativeTUniformWidth432 J K κmin:=min_le_left _ _
  have hw0:w≤1/100:=hwT.trans (min_le_left _ _)
  have hpw:w<Real.pi:=by linarith [Real.pi_gt_three]
  have hAnal:∀p∈actualHistoryComplexBox432 w,AnalyticAt ℂ F p:=
    fun p hp=>actualOldNativeFstarUniformAnalytic432 J steps step hA hJ hOdd hL hK hJK hKJ
      κmin σ σ' γ3 hmin hκ hκs hσ hσ' C w hw le_rfl p hp
  have hLo:∀s∈steps,1<s.L:=by
    intro s hs
    have hh:=(actualHistAdmissionWidths432 J steps hA s hs).2.1
    omega
  have hκo:∀s∈steps,0<s.κ:=fun s hs=>hmin.trans_le (hκ s hs)
  have hOdds:∀s∈steps,s.L%2=1:=fun s hs=>(actualHistAdmissionWidths432 J steps hA s hs).1
  have hReal:∀p∈actualHistoryComplexBox432 w,(∀i,(p i).im=0)→F p*histD1 p=0 ∧ histD1star p*F p=0:=by
    intro p hp hR
    have hCube:ActualHistoryRealCube432 p:=fun i=>⟨hR i,(hp i).1.trans (by linarith [Real.pi_gt_three])⟩
    exact actualOrdinaryBareCorrectedDefectClosure432 steps step row hLo hκo hOdds
      (by omega) (hmin.trans_le hκs) hOdd (by omega) hσ hσ' p hCube
  exact ⟨hw,hpw,actualOldNativeFstarComplexClosureBox432 S step row w hw hAnal hReal,
    actualOldNativeFstarDoubleBianchiBox432 S step row w hw hpw hAnal hReal⟩

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeFstarUniformDoubleBianchi432
