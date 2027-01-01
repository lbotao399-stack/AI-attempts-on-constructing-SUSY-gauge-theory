import ActualOldMatrixPathSameDerivative432
import ActualOldNativeProtectedMeanInsertion432
import Step05ActualOriginalProtectedMeanSmoothCore432
import Step05ActualOriginalNormalizedMeanGeneric432
import ActualOldDirectPredictorMeanPositive432
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The true protected matrix mean evaluated on the actual
inserted stored-link field and differentiable selected endpoint
frames has exactly the original reference-germ derivative, since
its path in (a,zL,zR) has the identical base and tangent. No
matrix norm substitution or arbitrary fit in the derivative. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped Matrix BigOperators ContDiff Topology
noncomputable section
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
local notation "A" => ActualFrameInput N.val
local notation "Z" => FrameVec I
local notation "E" => A×(Z×Z)

set_option maxHeartbeats 500000 in
theorem actualOldPhysicalReferenceGermDerivativeRebind432(U:Config N.val)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(q:ActualOldDirectCol432 N)
    (ψL ψR:ℝ→Z)(hL0:ψL 0=D.zL)(hR0:ψR 0=D.zR)
    (hLd:HasDerivAt ψL (actualFirstReferenceFrameVelocity432 N U
      (actualOrderedFrameTable D.rootL D.lift D.σL) D.zL (actualOldDirectFrameInput432 N q)) 0)
    (hRd:HasDerivAt ψR (actualFirstReferenceFrameVelocity432 N U
      (actualOrderedFrameTable D.rootR D.lift D.σR) D.zR (actualOldDirectFrameInput432 N q)) 0)
    (hn:actualOldDirectReferencePredictorMatrix432 N U D≠0):
    HasDerivAt (fun t=>actualOldDirectReferencePredictorMatrix432 N
      (actualOldPhysicalInsertedField432 U (t • actualOldDirectFrameInput432 N q))
      {D with zL:=ψL t,zR:=ψR t})
      (deriv (actualOldDirectReferencePredictorGerm432 N U D q) 0) 0:=by
  let b:=actualOldDirectFrameInput432 N q
  let vL:=actualFirstReferenceFrameVelocity432 N U (actualOrderedFrameTable D.rootL D.lift D.σL) D.zL b
  let vR:=actualFirstReferenceFrameVelocity432 N U (actualOrderedFrameTable D.rootR D.lift D.σR) D.zR b
  let x:E:=(0,(D.zL,D.zR))
  let v:E:=(b,(vL,vR))
  let p:=fun t:ℝ=>(t • b,(ψL t,ψR t))
  let pLin:=fun t:ℝ=>(t • b,(D.zL+t • vL,D.zR+t • vR))
  let Q:=fun az:E=>actualFirstProtectedConnectorMean432 U D.rootL D.rootR D.lift D.σL D.σR
    az.1 az.2.1 az.2.2 D.r0 L J D.axis D.member
  let F:=fun az:E=>actualFirstProtectedNormalizedMean432 (Q az)
  have hp0:p 0=x:=by simp [p,x,hL0,hR0]
  have hq0:pLin 0=x:=by simp [pLin,x]
  have hb:HasDerivAt (fun t:ℝ=>t • b) b 0:=by simpa using (hasDerivAt_id (𝕜:=ℝ) 0).smul_const b
  have hp:HasDerivAt p v 0:=hb.prodMk (hLd.prodMk hRd)
  have hvL:HasDerivAt (fun t:ℝ=>D.zL+t • vL) vL 0:=by
    rw [hasDerivAt_const_add_iff]
    simpa using (hasDerivAt_id (𝕜:=ℝ) 0).smul_const vL
  have hvR:HasDerivAt (fun t:ℝ=>D.zR+t • vR) vR 0:=by
    rw [hasDerivAt_const_add_iff]
    simpa using (hasDerivAt_id (𝕜:=ℝ) 0).smul_const vR
  have hq:HasDerivAt pLin v 0:=hb.prodMk (hvL.prodMk hvR)
  have hQ:∀i j:Fin 2,ContDiffAt ℝ ⊤ (fun az:E=>Q az i j) x:=fun i j=>
    (actualOldProtectedConnectorMeanEntrySmooth432 U D.rootL D.rootR D.lift D.σL D.σR D.r0 D.axis D.member i j).contDiffAt
  have hQn:Q x≠0:=by
    intro he
    apply hn
    unfold actualOldDirectReferencePredictorMatrix432
    change actualFirstProtectedNormalizedMean432 (Q x)=0
    simp [he,actualFirstProtectedNormalizedMean432]
  have hf:∀i j:Fin 2,DifferentiableAt ℝ (fun az:E=>F az i j) x:=fun i j=>
    (rawTopActualNormalizedMeanAtEntrySmooth432 x Q hQ hQn i j).differentiableAt (by simp)
  obtain ⟨d,hd⟩:=actualOldDirectProtectedGermDerivative432 N U D b
    (actualOldDirectProtectedMeanPositive432 N U D b hn)
  have hdRef:HasDerivAt (actualOldDirectReferencePredictorGerm432 N U D q) d 0:=by
    rw [actualOldDirectReferenceGermEq432]
    exact hd
  have hLin:HasDerivAt (fun t=>F (pLin t)) d 0:=hdRef
  have hP:=actualOldMatrixPathSameDerivative432 F p pLin x v d hp0 hq0 hp hq hf hLin
  have hdEq:deriv (actualOldDirectReferencePredictorGerm432 N U D q) 0=d:=by
    unfold deriv
    rw [(hasDerivAt_iff_hasFDerivAt.mp hdRef).fderiv]
    simp
  rw [hdEq]
  have he:(fun t=>actualOldDirectReferencePredictorMatrix432 N
      (actualOldPhysicalInsertedField432 U (t • actualOldDirectFrameInput432 N q))
      {D with zL:=ψL t,zR:=ψR t})=fun t=>F (p t):=by
    funext t
    rw [actualOldNativeDirectPredictorMatrixInsertion432]
  rw [he]
  exact hP
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldPhysicalReferenceGermDerivativeRebind432
