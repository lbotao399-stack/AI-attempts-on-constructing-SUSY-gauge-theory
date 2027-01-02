import ActualNativeHalfProjectionFieldC2_432
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix ENNReal
open Set
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
variable {I Read X:Type}[DecidableEq I][NormedAddCommGroup X][NormedSpace ℝ X]

/-- Full positive row/column majorants for the actual complete half
projection, retaining the identity and every series occurrence. -/
theorem actualNativeHalfProjectionBudget432(A E:ActualCountableColorPath I I Read)
    (P:ActualNativeCommonPathJetEnvelope432 A)(Q:ActualNativeCommonPathJetEnvelope432 E)
    (q0 q1 q2 b c:ℝ≥0∞)
    (ha0:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A P.e0) q0)
    (ha1:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A P.e1) q1)
    (ha2:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A P.e2) q2)
    (he0:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 E Q.e0) (1/4))
    (he1:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 E Q.e1) b)
    (he2:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 E Q.e2) c):
    let H:=actualNativeHalfProjectionPath432 A E
    let C:=actualNativeHalfProjectionEnvelope432 A E P Q
    let t:=ENNReal.ofReal ‖(1/2:ℂ)‖
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 H C.e0) (t*(1+q0*2))∧
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 H C.e1) (t*(0+(q1*2+q0*(2*(4*b)))))∧
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 H C.e2) (t*(0+(q2*2+2*(q1*(2*(4*b)))+q0*(2*(4*c+32*b^2))))):=by
  let V:=ActualCountableColorPath.series actualOldNativeBandBinomialCoefficient432 E.pow
  let C:=actualNativePathSeriesCommonEnvelope432 E.pow actualOldNativeBandBinomialCoefficient432 (actualNativePathPowCommonJetEnvelope432 E Q)
  let D:=actualNativePathCommonJetMul432 A V P C
  have hS:=actualNativeQuarterBinomialCommonJetBudget432 E Q b c he0 he1 he2
  have hM:=actualNativePathCommonJetMulBudget432 A V P C q0 2 q1 (2*(4*b)) q2 (2*(4*c+32*b^2)) ha0 hS.1 ha1 hS.2.1 ha2 hS.2.2
  let One:ActualCountableColorPath I I Read:=ActualCountableColorPath.one
  let O:ActualNativeCommonPathJetEnvelope432 One:=actualNativePathOneEnvelope432
  have hI0:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 One O.e0) 1:=by
    change ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 One actualNativePathOneEnvelope432.e0) 1
    rw [actualNativePathOneEnvelopeValueBank432]
    exact ⟨fun i=>le_of_eq (actualOldNativeColorPathOneRowPrice432 i),fun j=>le_of_eq (actualOldNativeColorPathOneColPrice432 j)⟩
  have hI1:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 One O.e1) 0:=actualNativePathZeroEnvelopeBudget432 _
  have hI2:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 One O.e2) 0:=actualNativePathZeroEnvelopeBudget432 _
  refine ⟨?_,?_,?_⟩
  · exact actualNativePathEnvelopeScaleBudget432 _ _ (1/2:ℂ) _
      (actualNativePathEnvelopeAddDisjointBudget432 One (A.mul V) O.e0 D.e0 _ _ hI0 hM.1)
  · exact actualNativePathEnvelopeScaleBudget432 _ _ (1/2:ℂ) _
      (actualNativePathEnvelopeAddDisjointBudget432 One (A.mul V) O.e1 D.e1 _ _ hI1 hM.2.1)
  · exact actualNativePathEnvelopeScaleBudget432 _ _ (1/2:ℂ) _
      (actualNativePathEnvelopeAddDisjointBudget432 One (A.mul V) O.e2 D.e2 _ _ hI2 hM.2.2)

/-- C² regularity of the full path sum, not any finite truncation.
The six original transport/error common budgets control the full physical projection. -/
theorem actualNativeHalfProjectionC2_432(A E:ActualCountableColorPath I I Read)
    (f:ActualNativePathField432 A X)(g:ActualNativePathField432 E X)
    (P:ActualNativeCommonPathJetEnvelope432 A)(Q:ActualNativeCommonPathJetEnvelope432 E)
    (s:Set X)(hs:IsOpen s)(hc:IsPreconnected s)(x0:X)(hx0:x0∈s)
    (hf:ActualNativeCommonFieldJetBound432 A f P s)(hg:ActualNativeCommonFieldJetBound432 E g Q s)
    (hA:∀i j p,1≤A.weight i j p)(hE:∀i j p,1≤E.weight i j p)
    (q0 q1 q2 b c:ℝ≥0∞)(hq0:q0≠⊤)(hq1:q1≠⊤)(hq2:q2≠⊤)(hb:b≠⊤)(hc':c≠⊤)
    (ha0:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A P.e0) q0)
    (ha1:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A P.e1) q1)
    (ha2:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A P.e2) q2)
    (he0:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 E Q.e0) (1/4))
    (he1:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 E Q.e1) b)
    (he2:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 E Q.e2) c)
    (i j:I)(u w:Fin 3):
    let H:=actualNativeHalfProjectionPath432 A E
    let G:=actualNativeHalfProjectionField432 A E f g
    ContDiffOn ℝ 2 (fun x=>∑'p:H.Path i j,G i j p x u w) s:=by
  let H:=actualNativeHalfProjectionPath432 A E
  let G:=actualNativeHalfProjectionField432 A E f g
  let C:=actualNativeHalfProjectionEnvelope432 A E P Q
  let t:=ENNReal.ofReal ‖(1/2:ℂ)‖
  let B0:=t*(1+q0*2)
  let B1:=t*(0+(q1*2+q0*(2*(4*b))))
  let B2:=t*(0+(q2*2+2*(q1*(2*(4*b)))+q0*(2*(4*c+32*b^2))))
  have hT:=actualNativeHalfProjectionFieldBound432 A E f g P Q s hf hg
  have hP:=actualNativeHalfProjectionBudget432 A E P Q q0 q1 q2 b c ha0 ha1 ha2 he0 he1 he2
  have h0:B0≠⊤:=by dsimp [B0,t];finiteness
  have h1:B1≠⊤:=by dsimp [B1,t];finiteness
  have h2:B2≠⊤:=by dsimp [B2,t];finiteness
  exact actualNativeCommonPathEntryC2Receiver432 H C G s hs hc x0 hx0 hT.smooth
    (actualNativeHalfProjectionWeight432 A E hA hE) B0 B1 B2 h0 h1 h2 hP.1 hP.2.1 hP.2.2 hT.value hT.first hT.second i j u w
#print axioms actualNativeHalfProjectionBudget432
#print axioms actualNativeHalfProjectionC2_432
end
end Step17Source.Occupied.Marked
