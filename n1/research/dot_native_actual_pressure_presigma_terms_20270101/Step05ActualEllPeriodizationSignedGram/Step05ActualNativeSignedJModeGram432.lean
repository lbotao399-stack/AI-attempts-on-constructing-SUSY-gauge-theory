import Step05ActualNativeSignedJPhysicalMode432
import ActualOldSignedHistorySplit432

/-! Actual old signed direct row mode Gram is the same old K at
the original momentum, for the true Wilson-start history. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualSixPhysicalRows851
open scoped Matrix BigOperators
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩

theorem rawTopNativeSignedJModeGram432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (h:RawTopOrdinarySignedChannel432)(m:LiftVector)(hm:actualPhysicalMeshMomentum432 N m∈physicalMomentumBox):
    let p:HistMomentum:=fun i=>(actualPhysicalMeshMomentum432 N m i:ℂ)
    let q:=histSignedMomentum (rawTopNativeSignedCochain432 h) p
    let C:=actualOldC1Signed432 (rawTopNativeSignedCochain432 h) p
    let P:=actualJSymbol (actualOldDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot q*
      histD1 q*C
    Pᴴ*P=actualHistCurvatureK432 (actualOldDiagonalHistory432 steps) p:=by
  intro p q C P
  let S:=actualOldDiagonalHistory432 steps
  let σ:=rawTopNativeSignedCochain432 h
  let U:=actualJSymbol S row.σfine row.cdfine row.fineRoot q*histD1 q
  have hp:∀i,(p i).im=0:=by intro i;simp [p]
  let n:=rawTopNativeSignedMesh432 h m
  have hn:(fun i=>(actualPhysicalMeshMomentum432 N n i:ℂ))=q:=rawTopNativeSignedMeshMomentum432 h m
  have hb:=rawTopNativeSignedMeshInPhysicalBox432 h m hm
  have hq:q∈actualHistoryRealCompact432 (3*Real.pi/2):=by
    refine ⟨actualPhysicalMeshMomentum432 N n,?_,?_⟩
    · constructor
      · intro i;linarith [(hb i).1,Real.pi_pos]
      · intro i;linarith [(hb i).2,Real.pi_pos]
    · change (fun i=>(actualPhysicalMeshMomentum432 N n i:ℂ))=q
      exact hn
  have hOdd:∀s∈steps,s.L%2=1:=fun s hs=>(actualHistAdmissionWidths432 J steps hA s hs).1
  have hSigned:ActualOldSignedHistorySplit432 S σ:=actualOldSignedBareHistory432 steps σ hOdd
  have hU:Uᴴ*U=actualHistCurvatureK432 S q:=
    rawTopNativeOldJCurvatureGram432 J steps hA hJ κmin hmin hκ row hRow q hq
  change (U*C)ᴴ*(U*C)=_
  calc
    _=Cᴴ*(Uᴴ*U)*C:=by rw [Matrix.conjTranspose_mul];simp only [Matrix.mul_assoc]
    _=Cᴴ*actualHistCurvatureK432 S q*C:=by rw [hU]
    _=_:=rawTopNativeSignedKRealGram432 S σ hSigned p hp

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedJModeGram432
