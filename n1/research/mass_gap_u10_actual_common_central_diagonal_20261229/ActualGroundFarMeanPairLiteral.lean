import XuGap.ActualGroundFarMeanPairAbstract
noncomputable section
open Set Metric
open scoped InnerProductSpace
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} (F:ContinuumFields S.resolution ι)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))

abbrev ActualGridIndex (n:ℕ):Type:=
  Fin (actualFarN n) × Fin (actualFarN n) × Fin (actualFarN n) × Fin (actualFarN n)

def actualGridTuple (n:ℕ) (j:ActualGridIndex n):Fin 4→Fin (actualFarN n):=
  ![j.1,j.2.1,j.2.2.1,j.2.2.2]

def actualFarMeanLiteral (S:JointSpectrum H) (n:ℕ) (v:H):H:=
  (((actualFarN n:ℝ)⁻¹)^4:ℝ) •
    ∑ j:ActualGridIndex n,S.U (actualFarPoint n (actualGridTuple n j)) v

include hTrans in
theorem actualGroundFarMeanPairLiteral (l q:List (ActualGroundAtom F)) (r:ℝ)
    (hl:∀ A∈l,tsupport A.f⊆closedBall 0 r)
    (hq:∀ A∈q,tsupport A.f⊆closedBall 0 r)
    (n:ℕ) (hR:2*r<(n:ℝ)+1) (u v:H):
    ⟪(actualGroundAtomBack l ((S.input 0).includeBand u):H),
      actualFarMeanLiteral S n (actualGroundAtomAct q ((S.input 0).includeBand v):H)⟫_ℂ=
      actualGroundSign (actualGroundWordParity l) (actualGroundWordParity q)*
        ⟪actualFarMeanLiteral S n (actualGroundAtomBack q ((S.input 0).includeBand u):H),
        (actualGroundAtomAct l ((S.input 0).includeBand v):H)⟫_ℂ:=by
  let x:=(actualGroundAtomBack l ((S.input 0).includeBand u):H)
  let y:=(actualGroundAtomAct l ((S.input 0).includeBand v):H)
  let A:(ActualGridIndex n)→H:=fun j=>S.U (actualFarPoint n (actualGridTuple n j))
    (actualGroundAtomAct q ((S.input 0).includeBand v):H)
  let B:(ActualGridIndex n)→H:=fun j=>S.U (actualFarPoint n (actualGridTuple n j))
    (actualGroundAtomBack q ((S.input 0).includeBand u):H)
  have h:∀ j,⟪x,A j⟫_ℂ=actualGroundSign (actualGroundWordParity l) (actualGroundWordParity q)*⟪B j,y⟫_ℂ:=
    fun j=>actualGroundFarPair F hTrans l q r hl hq n (actualGridTuple n j) hR u v
  exact actualGroundFarMeanPairAbstract (((actualFarN n:ℝ)⁻¹)^4)
    (actualGroundSign (actualGroundWordParity l) (actualGroundWordParity q)) A B x y h

#print axioms XuGap.actualGroundFarMeanPairLiteral
end XuGap
