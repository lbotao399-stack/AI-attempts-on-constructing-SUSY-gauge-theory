import ActualOldOrdinaryPaperGraphProjection432
import OriginalOccupiedBandBilinearPole851
/-! Same old actual bilinear occupied-band pole cancellation
from original source. The actual regular B7 f=D/H and w=N/H
become the literal Paper chiral graph P blocks on D≠0, H≠0.
No arbitrary projector, no real conjugation inside complex strip. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix Complex XuGap.OriginalOccupiedBandBilinearPole851
open scoped Matrix BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryPaperPoleGraphBlocks432(D A W:ℂ)(u d:Fin 4→ℂ)
    (hd:dot d d=D*W)(hD:D≠0)(hH:denominator D A W u d≠0):
    let Hden:=denominator D A W u d
    let v:=fun i=>u i+A*d i/D
    let f:=D/Hden
    let P:=actualOldOrdinaryPaperBandProjection432 f (fun i=>numerator D A u d i/Hden)
    let X:=actualOldOrdinaryPaperGraphX432 v
    let Y:=actualOldOrdinaryPaperGraphY432 v
    P.submatrix actualOldOrdinaryPlusSpin432 actualOldOrdinaryPlusSpin432=
      f • (1:Matrix (Fin 2) (Fin 2) ℂ) ∧
    P.submatrix actualOldOrdinaryMinusSpin432 actualOldOrdinaryPlusSpin432=f • X ∧
    P.submatrix actualOldOrdinaryPlusSpin432 actualOldOrdinaryMinusSpin432=f • Y ∧
    P.submatrix actualOldOrdinaryMinusSpin432 actualOldOrdinaryMinusSpin432=f • (X*Y):=by
  dsimp
  let Hden:=denominator D A W u d
  let v:=fun i=>u i+A*d i/D
  let f:=D/Hden
  have hden:1+actualOldOrdinaryPaperDot432 v=Hden/D:=by
    exact originalBandDotPunctured D A W u d hd hD
  have hf:f*(1+actualOldOrdinaryPaperDot432 v)=1:=by
    rw [hden];dsimp [f,Hden];field_simp
  have hw:(fun i=>numerator D A u d i/Hden)=(fun i=>f*v i):=by
    funext i
    have h:=originalBandVectorPunctured D A u d hD i
    dsimp [f,v,Hden];rw [h];field_simp
  change
    (actualOldOrdinaryPaperBandProjection432 f (fun i=>numerator D A u d i/Hden)).submatrix
      actualOldOrdinaryPlusSpin432 actualOldOrdinaryPlusSpin432=f • (1:Matrix (Fin 2) (Fin 2) ℂ) ∧
    (actualOldOrdinaryPaperBandProjection432 f (fun i=>numerator D A u d i/Hden)).submatrix
      actualOldOrdinaryMinusSpin432 actualOldOrdinaryPlusSpin432=f • actualOldOrdinaryPaperGraphX432 v ∧
    (actualOldOrdinaryPaperBandProjection432 f (fun i=>numerator D A u d i/Hden)).submatrix
      actualOldOrdinaryPlusSpin432 actualOldOrdinaryMinusSpin432=f • actualOldOrdinaryPaperGraphY432 v ∧
    (actualOldOrdinaryPaperBandProjection432 f (fun i=>numerator D A u d i/Hden)).submatrix
      actualOldOrdinaryMinusSpin432 actualOldOrdinaryMinusSpin432=f •
        (actualOldOrdinaryPaperGraphX432 v*actualOldOrdinaryPaperGraphY432 v)
  rw [hw]
  exact actualOldOrdinaryPaperBandGraphBlocks432 f v hf
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryPaperPoleGraphBlocks432
