import ActualOldOrdinaryOriginalCompressionShapes432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators
set_option maxHeartbeats 1800000
attribute [local instance] Classical.propDecidable
variable {N M:ℕ}{Read:Type}
def actualOldOrdinaryOriginalCompressionPairedProduct432
    (s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep)
    (Vf Vcolumn:((Fin 4→ZMod N)×Fin 4)→SU2)(Ustar:((Fin 4→ZMod M)×Fin 4)→SU2)
    (cutF:Fin 4→ZMod N)(cutC:Fin 4→ZMod M)(η K a:ℝ)
    (readF readColumn:((Fin 4→ZMod N)×Fin 4)→List Read)(readC:((Fin 4→ZMod M)×Fin 4)→List Read)
    (Gin:ActualOldOrdinaryOriginalFineBank432 N Read)(z ζ:ℂ):
    ActualOldOrdinaryOriginalCompressionPaired432 (ActualOldOrdinaryOriginalCompression432 N M) Read :=by
  let S:=actualOldOrdinaryOriginalVariableColumnBank432 N M s.L (s.J-1) Vcolumn cutF readColumn a
  let Sf:=actualOldOrdinaryOriginalVariableColumnBank432 N M s.L (s.J-1) (fun _=>1) cutF readColumn a
  let P:=actualOldOrdinaryOriginalBandProjectionBank432 N tail Vf cutF η K readF 1 a
  let Pf:=actualOldOrdinaryOriginalBandProjectionBank432 N tail (fun _=>1) cutF η K readF 1 a
  let H:=actualOldOrdinaryOriginalBandProjectionBank432 M (s::tail) Ustar cutC η K readC s.L a
  let Hf:=actualOldOrdinaryOriginalBandProjectionBank432 M (s::tail) (fun _=>1) cutC η K readC s.L a
  let A:=actualOldOrdinaryOriginalContourCorrectorBank432 N M s tail ζ Vcolumn cutF readColumn a
  let Af:=actualOldOrdinaryOriginalContourCorrectorBank432 N M s tail ζ (fun _=>1) cutF readColumn a
  let hS:ActualOldOrdinaryOriginalShape432 S Sf:=actualOldOrdinaryOriginalColumnShape432 N M s.L (s.J-1) Vcolumn (fun _=>1) cutF readColumn a
  let hP:ActualOldOrdinaryOriginalShape432 P Pf:=actualOldOrdinaryOriginalBandProjectionShape432 N tail Vf (fun _=>1) cutF η K readF 1 a
  let hH:ActualOldOrdinaryOriginalShape432 H Hf:=actualOldOrdinaryOriginalBandProjectionShape432 M (s::tail) Ustar (fun _=>1) cutC η K readC s.L a
  let hA:ActualOldOrdinaryOriginalShape432 A Af:=actualOldOrdinaryOriginalCorrectorShape432 N M s tail ζ Vcolumn (fun _=>1) cutF readColumn a
  let hG:ActualOldOrdinaryOriginalShape432 Gin (Gin.scale 0):=⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl,fun _ _ _=>rfl,fun _ _ _=>rfl⟩
  let h:=actualOldOrdinaryOriginalCompressionProductShape432 hS hP hG hH hA z 0 ζ
  exact ⟨actualOldOrdinaryOriginalCompressionProduct432 S P Gin H z ζ A,
    actualOldOrdinaryOriginalCompressionProduct432 Sf Pf (Gin.scale 0) Hf 0 ζ Af,h.equiv,fun i j p=>h.lift_eq i j p⟩

def actualOldOrdinaryOriginalCompressionKTBank432
    (s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep)
    (Vf Vcolumn:((Fin 4→ZMod N)×Fin 4)→SU2)(Ustar:((Fin 4→ZMod M)×Fin 4)→SU2)
    (cutF:Fin 4→ZMod N)(cutC:Fin 4→ZMod M)(η K a:ℝ)
    (readF readColumn:((Fin 4→ZMod N)×Fin 4)→List Read)(readC:((Fin 4→ZMod M)×Fin 4)→List Read)
    (Gin:ActualOldOrdinaryOriginalFineBank432 N Read)(z:ℂ):=
  let S:=actualOldOrdinaryOriginalVariableColumnBank432 N M s.L (s.J-1) Vcolumn cutF readColumn a
  let P:=actualOldOrdinaryOriginalBandProjectionBank432 N tail Vf cutF η K readF 1 a
  let H:=actualOldOrdinaryOriginalBandProjectionBank432 M (s::tail) Ustar cutC η K readC s.L a
  let B:=actualOldOrdinaryOriginalColorStationaryB432 Gin P
  let A:=actualOldOrdinaryOriginalContourCorrectorBank432 N M s tail 0 Vcolumn cutF readColumn a
  let F:=actualOldOrdinaryOriginalCompressionPairedProduct432 s tail Vf Vcolumn Ustar cutF cutC η K a readF readColumn readC Gin z 0
  let E:=actualOldOrdinaryOriginalCompressionResidual432 F s.L Vcolumn readColumn a
  actualOldOrdinaryOriginalColorKT432 S P B H (actualOldOrdinaryOriginalCompressionInverse432 A E) z
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalCompressionPairedProduct432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalCompressionKTBank432
