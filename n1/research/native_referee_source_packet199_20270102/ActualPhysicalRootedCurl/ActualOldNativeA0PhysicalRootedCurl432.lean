import ActualOldNativeA0StoredRootedExterior432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeAdditiveAxialCurl851
open XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Matrix
variable {N M:ℕ+}
local instance physicalCurlN:NeZero N.val:=⟨N.ne_zero⟩
local instance physicalCurlM:NeZero M.val:=⟨M.ne_zero⟩
theorem actualOldNativeA0PhysicalRootedCurl432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)
    (hJK:step.J≤J)(hKJ:J≤step.J+1)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hn:N.val=step.L*M.val)(B:RawTopPhysicalPotential432 M.val)(x:Site N.val)(j i:Fin 4)(hji : j < i)(c:Fin 3)(b:Fin 4→Bool):
    let r:=actualA0CenteredResidueLift432 step (actualA0OriginalNativeRegisteredResidue432 step x)
    let I:=actualOldNativeStoredFace432 j i hji
    let root:=actualOldNativeA0StoredRoot432 (M:=M) step x
    let w:=actualOldNativeA0UniformWidth432 J step.J κmin
    let η:=w/2
    let a:=η/12
    let C:=16*(actualOldNativeA0CurlConstant432 J step.J κmin w/(step.L:ℝ)^2)
    let f:=fun (d:LiftVector)(k:Fin 4)=>actualOldNativeA0CurlLiftCoeff432 (actualOldDiagonalHistory432 steps) step r d I k
    let y:=fun d:LiftVector=>endSigned root (canonicalRoute d)
    let A:Cochain M.val:=fun e=>B e c
    0<a ∧ 0≤C ∧
    (∀k:Fin 4,Summable (fun d:LiftVector=>|f d k|)) ∧
    (∀k:Fin 4,Summable (actualOldOrdinaryStationaryFaceCoeffMass432 b root k a (fun d=>f d k)) ∧
     (∑'d,actualOldOrdinaryStationaryFaceCoeffMass432 b root k a (fun d=>f d k) d)≤C*(36*Real.exp (8*a)*∑'d:LiftVector,(1+(actualOrdinaryEllCoverLength432 d:ℝ))^2*Real.exp (-(η-6*a)*(actualOrdinaryEllCoverLength432 d:ℝ)))) ∧
    (∀k:Fin 4,Summable (actualOldOrdinaryStationaryWindingCoeffMass432 b root k a (fun d=>f d k)) ∧
     (∑'d,actualOldOrdinaryStationaryWindingCoeffMass432 b root k a (fun d=>f d k) d)≤C*(2*Real.exp (2*a+η/2)*Real.exp (-η*(M.val:ℝ)/4)*∑'d:LiftVector,(1+(actualOrdinaryEllCoverLength432 d:ℝ))^2*Real.exp (-(η/2-2*a)*(actualOrdinaryEllCoverLength432 d:ℝ)))) ∧
    (curl (fun e=>rawTopOriginalNativeStationaryA0432 N M steps step B e c) x j i=
      (∑k:Fin 4,∑'d:LiftVector,f d k*sumSigned A root (actualOldOrdinaryStationaryWroute432 b root (y d,k)))+
      (∑k:Fin 4,∑'d:LiftVector,f d k*((actualOldOrdinaryStationaryRootHits432 b root (y d,k)).map (actualOldOrdinaryStationaryFaceHitValue432 A root)).sum)):=by
  intro r I root w η a C f y A
  have hr:∀k,|(r k:ℝ)|≤(step.L:ℝ)/2:=rawTopNativeDirectA0CenteredLiftBound432 step _
  obtain ⟨ha,hC,hAbs,hFace,hWind,hEval⟩:=actualOldNativeA0CurlRootedLeaf432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs r hr I b root A
  refine ⟨ha,hC,hAbs,hFace,hWind,?_⟩
  rw [←actualOldNativeA0StoredExteriorIsCurl432 step steps B x j i hji c,
    actualOldNativeA0StoredExteriorAction432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs hn B x]
  simp_rw [actualOldNativeA0EndpointSignedRoute432]
  change (∑'d:LiftVector,∑k:Fin 4,f d k*A (y d,k))=_
  rw [Summable.tsum_finsetSum (fun k _=>actualOldOrdinaryStationaryLiftStoredReadSummable432 root k (fun d=>f d k) (hAbs k) A)]
  exact hEval
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeA0PhysicalRootedCurl432
