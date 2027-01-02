import ActualOldNativeA0CurlLiftPrice432
import ActualOldOrdinaryStationaryRootCoeffShell432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
variable {N:ℕ}[NeZero N]
theorem actualOldNativeA0CurlRootedLeaf432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)(r:LiftVector)(hr:∀i,|(r i:ℝ)|≤(step.L:ℝ)/2)(I:HistFace 2)(b:Fin 4→Bool)(x:Site N)(A:Cochain N):
  let w:=actualOldNativeA0UniformWidth432 J step.J κmin
  let η:=w/2
  let a:=η/12
  let C:=16*(actualOldNativeA0CurlConstant432 J step.J κmin w/(step.L:ℝ)^2)
  let c:=fun (d:LiftVector)(j:Fin 4)=>actualOldNativeA0CurlLiftCoeff432 (actualOldDiagonalHistory432 steps) step r d I j
  let y:=fun d:LiftVector=>endSigned x (canonicalRoute d)
  0<a ∧ 0≤C ∧
  (∀j:Fin 4,Summable (fun d:LiftVector=>|c d j|)) ∧
  (∀j:Fin 4,Summable (actualOldOrdinaryStationaryFaceCoeffMass432 b x j a (fun d=>c d j)) ∧
    (∑'d,actualOldOrdinaryStationaryFaceCoeffMass432 b x j a (fun d=>c d j) d)≤C*(36*Real.exp (8*a)*∑'d:LiftVector,(1+(actualOrdinaryEllCoverLength432 d:ℝ))^2*Real.exp (-(η-6*a)*(actualOrdinaryEllCoverLength432 d:ℝ)))) ∧
  (∀j:Fin 4,Summable (actualOldOrdinaryStationaryWindingCoeffMass432 b x j a (fun d=>c d j)) ∧
    (∑'d,actualOldOrdinaryStationaryWindingCoeffMass432 b x j a (fun d=>c d j) d)≤C*(2*Real.exp (2*a+η/2)*Real.exp (-η*(N:ℝ)/4)*∑'d:LiftVector,(1+(actualOrdinaryEllCoverLength432 d:ℝ))^2*Real.exp (-(η/2-2*a)*(actualOrdinaryEllCoverLength432 d:ℝ)))) ∧
  ((∑j:Fin 4,∑'d:LiftVector,c d j*A (y d,j))=
      (∑j:Fin 4,∑'d:LiftVector,c d j*sumSigned A x (actualOldOrdinaryStationaryWroute432 b x (y d,j)))+
      (∑j:Fin 4,∑'d:LiftVector,c d j*((actualOldOrdinaryStationaryRootHits432 b x (y d,j)).map (actualOldOrdinaryStationaryFaceHitValue432 A x)).sum)):=by
  intro w η a C c y
  have hw:0<w:=actualOldNativeA0UniformWidthPositive432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs
  have hη:0<η:=by dsimp [η];linarith
  have hηw:η<w:=by dsimp [η];linarith
  have ha:0<a:=by dsimp [a];linarith
  have h6:6*a<η:=by dsimp [a];linarith
  have h4:4*a<η:=by dsimp [a];linarith
  have hC0:=actualOldNativeA0UniformConstantNonnegative432 J step.J κmin w hmin
  have hC:0≤C:=by dsimp [C,actualOldNativeA0CurlConstant432];positivity
  have hCap (d:LiftVector)(j:Fin 4):|c d j|≤C*Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ)):=actualOldNativeA0CurlLiftCap432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs w η hη hηw (le_refl w) r d hr I j
  have hAbs(j:Fin 4):Summable (fun d:LiftVector=>|c d j|):=actualOldOrdinaryStationaryRootCoeffAbs432 (fun d=>c d j) C η hC hη (fun d=>hCap d j)
  have hDiv(d:LiftVector):(∑j:Fin 4,(c (d-Pi.single j 1) j-c d j))=0:=actualOldNativeA0CurlUniformWard432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs w hw (le_refl w) r d I
  refine ⟨ha,hC,hAbs,?_,?_,?_⟩
  · intro j
    exact actualOldOrdinaryStationaryFaceCoeffShell432 b x j a η C ha.le h6 hC (fun d=>c d j) (fun d=>hCap d j)
  · intro j
    exact actualOldOrdinaryStationaryWindingCoeffShell432 b x j a η C ha.le h4 hC (fun d=>c d j) (fun d=>hCap d j)
  · exact actualOldOrdinaryStationaryLiftRootedSignedEval432 b x A c hAbs hDiv
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeA0CurlRootedLeaf432
