import XuGap.ActualGroundFarMeanPairLiteral
import XuGap.ActualGroundOddFromGraded
noncomputable section
open Set Metric Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} (F:ContinuumFields S.resolution ι)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))
  (hStrong:∀ v:H,Tendsto (fun n=>actualFarMeanLiteral S n v) atTop (𝓝 (S.cut 0 v)))

include hTrans hStrong in
theorem actualGroundCorner_directGraded (l q:List (ActualGroundAtom F)):
    actualGroundAtomCorner l*actualGroundAtomCorner q=
      actualGroundSign (actualGroundWordParity l) (actualGroundWordParity q)•
        (actualGroundAtomCorner q*actualGroundAtomCorner l):=by
  obtain ⟨r,hr,hl⟩:=actualGroundWord_radius F l
  obtain ⟨s,hs,hq⟩:=actualGroundWord_radius F q
  let d:=max r s
  have hl':∀ A∈l,tsupport A.f⊆closedBall 0 d:=
    fun A hA=>(hl A hA).trans (closedBall_subset_closedBall (le_max_left _ _))
  have hq':∀ A∈q,tsupport A.f⊆closedBall 0 d:=
    fun A hA=>(hq A hA).trans (closedBall_subset_closedBall (le_max_right _ _))
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.smul_apply,inner_smul_right,actualGroundAtomCorner_mulMatrix,
    actualGroundAtomCorner_mulMatrix]
  rw [←(S.cut_band 0).hermitian (actualGroundAtomBack q ((S.input 0).includeBand u):H)
    (actualGroundAtomAct l ((S.input 0).includeBand v):H)]
  have hL:Tendsto (fun n=>⟪(actualGroundAtomBack l ((S.input 0).includeBand u):H),
      actualFarMeanLiteral S n (actualGroundAtomAct q ((S.input 0).includeBand v):H)⟫_ℂ)
      atTop (𝓝 ⟪(actualGroundAtomBack l ((S.input 0).includeBand u):H),
      S.cut 0 (actualGroundAtomAct q ((S.input 0).includeBand v):H)⟫_ℂ):=
    tendsto_const_nhds.inner (hStrong _)
  have hR:Tendsto (fun n=>actualGroundSign (actualGroundWordParity l) (actualGroundWordParity q)*
      ⟪actualFarMeanLiteral S n (actualGroundAtomBack q ((S.input 0).includeBand u):H),
      (actualGroundAtomAct l ((S.input 0).includeBand v):H)⟫_ℂ) atTop
      (𝓝 (actualGroundSign (actualGroundWordParity l) (actualGroundWordParity q)*
      ⟪S.cut 0 (actualGroundAtomBack q ((S.input 0).includeBand u):H),
      (actualGroundAtomAct l ((S.input 0).includeBand v):H)⟫_ℂ)):=
    ((hStrong _).inner tendsto_const_nhds).const_mul _
  apply tendsto_nhds_unique_of_eventuallyEq hL hR
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_gt_atTop (2*d)] with n hn
  exact actualGroundFarMeanPairLiteral F hTrans l q d hl' hq' n (by linarith) u v

include hTrans hStrong in
theorem actualGroundCorner_directOdd (l:List (ActualGroundAtom F))
    (hOdd:actualGroundWordParity l=true):actualGroundAtomCorner l=0:=by
  apply actualGroundOddFromGraded l
  have h:=actualGroundCorner_directGraded F hTrans hStrong l (l.reverse.map ActualGroundAtom.back)
  rw [actualGroundWordParity_back,hOdd] at h
  simpa [actualGroundSign] using h

include hTrans hStrong in
theorem actualGroundCorner_directComm (l q:List (ActualGroundAtom F)):
    Commute (actualGroundAtomCorner l) (actualGroundAtomCorner q):=by
  by_cases hL:actualGroundWordParity l=true
  · rw [actualGroundCorner_directOdd F hTrans hStrong l hL]
    exact Commute.zero_left _
  by_cases hQ:actualGroundWordParity q=true
  · rw [actualGroundCorner_directOdd F hTrans hStrong q hQ]
    exact Commute.zero_right _
  have h:=actualGroundCorner_directGraded F hTrans hStrong l q
  simpa [Commute,SemiconjBy,actualGroundSign,hL,hQ] using h

#print axioms XuGap.actualGroundCorner_directGraded
#print axioms XuGap.actualGroundCorner_directOdd
#print axioms XuGap.actualGroundCorner_directComm
end XuGap
