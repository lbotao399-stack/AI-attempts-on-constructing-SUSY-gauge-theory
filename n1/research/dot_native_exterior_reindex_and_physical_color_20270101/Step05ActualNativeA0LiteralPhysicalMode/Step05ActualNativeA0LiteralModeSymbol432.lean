import ActualOrdinaryA0LiteralPhysicalFourierInversion432
import ActualOrdinaryA0LiteralCenteredWeightedPhysicalCover432
import ActualOrdinaryRegisteredRawCenteredCoordinate432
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

theorem rawTopNativeA0LiteralModeSymbol432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)(hκ:∀s∈steps,0<s.κ)
    (hL':1<step.L)(hOdd':step.L%2=1)(hJ:0<step.J)(hκ':0<step.κ)
    (x:Site N.val)(i j:Fin 4)(a:HistAlias M.val):
    let m:=actualPhysicalCenteredMeshIndex432 M a
    let p:=actualPhysicalMeshMomentum432 M m
    let r:=actualA0OriginalNativeRegisteredResidue432 step x
    HasSum (fun z:LiftVector=>(actualA0LiteralCenteredPhysicalCoeff432
      (actualOrdinaryBareDiagonalHistory432 steps) step r i j z:ℂ)*
      Complex.exp (Complex.I*(dotLift p z:ℂ)))
      (∑l:HistAlias step.L,Complex.exp (Complex.I*(∑k,histAliasMomentum step.L
        (fun k=>(p k:ℂ)) l k*(actualA0CenteredResidueLift432 step r k:ℂ)))*
        actualRegularA0Alias (actualOrdinaryBareDiagonalHistory432 steps) step
          (fun k=>(p k:ℂ)) l i j):=by
  intro m p r
  let pbox:ActualPhysicalClosedMomentum432:=⟨p,actualPhysicalCenteredMeshInBox432 M a⟩
  have h:=actualFlagshipBareA0LiteralPhysicalFourierHasSum432 steps step hL hOdd hκ
    hL' hOdd' hJ hκ' (actualA0CenteredResidueLift432 step r) i j pbox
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
#print axioms Step17Source.Occupied.Marked.rawTopNativeA0LiteralModeSymbol432
