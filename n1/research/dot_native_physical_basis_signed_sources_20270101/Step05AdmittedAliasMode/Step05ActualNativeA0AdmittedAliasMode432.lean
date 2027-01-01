import Step05ActualNativeA0AdmittedFourier432
import ActualOldPhysicalCoordinateMeshDFTCore432

noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Matrix
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

theorem rawTopNativeA0AdmittedAliasMode432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd':step.L%2=1)(hL':3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκ':κmin≤step.κ)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)
    (r:LiftVector)(hr:∀i,|(r i:ℝ)|≤(step.L:ℝ)/2)(i j:Fin 4)(a:HistAlias M.val):
    let m:=actualPhysicalCenteredMeshIndex432 M a
    let p:=actualPhysicalMeshMomentum432 M m
    HasSum (fun z:LiftVector=>(actualPhysicalFourierCoefficient (actualOrdinaryCellSymbol step.L
      (fun l q=>actualRegularA0Alias (actualOrdinaryBareDiagonalHistory432 steps) step
        (fun k=>(q k:ℂ)) l) r) z i j:ℂ)*
      Complex.exp (Complex.I*(dotLift p z:ℂ)))
      (∑l:HistAlias step.L,Complex.exp (Complex.I*(∑k,histAliasMomentum step.L
        (fun k=>(p k:ℂ)) l k*(r k:ℂ)))*
        actualRegularA0Alias (actualOrdinaryBareDiagonalHistory432 steps) step
          (fun k=>(p k:ℂ)) l i j):=by
  intro m p
  let pbox:ActualPhysicalClosedMomentum432:=⟨p,actualPhysicalCenteredMeshInBox432 M a⟩
  have h:=rawTopNativeA0AdmittedFourierHasSum432 J steps step hA hJ hOdd' hL' hK hJK hKJ κmin hmin hκ hκ' hL hOdd r hr i j pbox
  convert h using 1
  · rfl
  · unfold actualOrdinaryCellSymbol
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro l _
    congr 2
    unfold dotLift physicalAliasMomentum histAliasMomentum
    dsimp [pbox]
    push_cast
    congr 1
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeA0AdmittedAliasMode432