import ActualOldOrdinaryOriginalCorrectedKTSplit432
import ActualOldOrdinaryOriginalCompressionShapes432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {N M:ℕ}{Read:Type}

def actualOldOrdinaryOriginalPathRight432 {I J K:Type}(A:ActualCountableColorPath (I⊕J) K Read):ActualCountableColorPath J K Read where
  Path i j:=A.Path (.inr i) j
  coeff i j:=A.coeff (.inr i) j
  lift i j:=A.lift (.inr i) j
  reads i j:=A.reads (.inr i) j
  weight i j:=A.weight (.inr i) j
  weight_nonneg i j p:=A.weight_nonneg (.inr i) j p

theorem actualOldOrdinaryOriginalPathRightRow432 {I J K:Type}(A:ActualCountableColorPath I K Read)(B:ActualCountableColorPath J K Read):
    actualOldOrdinaryOriginalPathRight432 (actualOldOrdinaryOriginalPathRow432 A B)=B:=rfl

def actualOldOrdinaryOriginalColorY432
    (S:ActualCountableColorPath (ActualOldOrdinaryOriginalNativeSpin432 N) (ActualOldOrdinaryOriginalNativeSpin432 M) Read)
    (H:ActualOldOrdinaryOriginalFineBank432 M Read)
    (KT:ActualCountableColorPath (ActualOldOrdinaryOriginalNativeSpin432 N⊕ActualOldOrdinaryOriginalNativeSpin432 M) (ActualOldOrdinaryOriginalCompression432 N M) Read)(z:ℂ):
    ActualOldOrdinaryOriginalFineBank432 M Read :=
  (((actualOldOrdinaryOriginalPathRight432 KT).mul (actualOldOrdinaryOriginalColorAG432 S z)).mul H).scale (-1)

theorem actualOldOrdinaryOriginalColorYExact432
    (S:ActualCountableColorPath (ActualOldOrdinaryOriginalNativeSpin432 N) (ActualOldOrdinaryOriginalNativeSpin432 M) Read)
    (P B:ActualOldOrdinaryOriginalFineBank432 N Read)(H:ActualOldOrdinaryOriginalFineBank432 M Read)
    (Zinv:ActualCountableColorPath (ActualOldOrdinaryOriginalCompression432 N M) (ActualOldOrdinaryOriginalCompression432 N M) Read)(z:ℂ):
    actualOldOrdinaryOriginalColorY432 S H (actualOldOrdinaryOriginalColorKT432 S P B H Zinv z) z =
      (((((ActualCountableColorPath.one.add (H.scale (-1))).mul (actualOldOrdinaryOriginalColorAG432 S (star z)).adj).mul Zinv).mul (actualOldOrdinaryOriginalColorAG432 S z)).mul H).scale (-1):=rfl

def actualOldOrdinaryOriginalStationaryResidualBank432 (H Y G:ActualOldOrdinaryOriginalFineBank432 M Read):ActualOldOrdinaryOriginalFineBank432 M Read:=
  ((ActualCountableColorPath.one.add (H.scale (-1))).mul (Y.add (G.scale (-1)))).mul H

def actualOldOrdinaryOriginalPairedInverse432
    (s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep)
    (Vf Vcolumn:((Fin 4→ZMod N)×Fin 4)→SU2)(Ustar:((Fin 4→ZMod M)×Fin 4)→SU2)
    (cutF:Fin 4→ZMod N)(cutC:Fin 4→ZMod M)(η K a:ℝ)
    (readF readColumn:((Fin 4→ZMod N)×Fin 4)→List Read)(readC:((Fin 4→ZMod M)×Fin 4)→List Read)
    (Gin:ActualOldOrdinaryOriginalFineBank432 N Read)(z:ℂ):=
  let A:=actualOldOrdinaryOriginalContourCorrectorBank432 N M s tail 0 Vcolumn cutF readColumn a
  let F:=actualOldOrdinaryOriginalCompressionPairedProduct432 s tail Vf Vcolumn Ustar cutF cutC η K a readF readColumn readC Gin z 0
  let E:=actualOldOrdinaryOriginalCompressionResidual432 F s.L Vcolumn readColumn a
  actualOldOrdinaryOriginalCompressionInverse432 A E

def actualOldOrdinaryOriginalCoarseOutputCore432
    (S:ActualCountableColorPath (ActualOldOrdinaryOriginalNativeSpin432 N) (ActualOldOrdinaryOriginalNativeSpin432 M) Read)
    (Zinv:ActualCountableColorPath (ActualOldOrdinaryOriginalCompression432 N M) (ActualOldOrdinaryOriginalCompression432 N M) Read)(z:ℂ):ActualOldOrdinaryOriginalFineBank432 M Read:=
  ((((actualOldOrdinaryOriginalColorAG432 S (star z)).adj).mul Zinv).mul (actualOldOrdinaryOriginalColorAG432 S z)).scale (-1)

def actualOldOrdinaryOriginalPairedOutputGraph432
    (s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep)
    (Vf Vcolumn:((Fin 4→ZMod N)×Fin 4)→SU2)(Ustar:((Fin 4→ZMod M)×Fin 4)→SU2)
    (cutF:Fin 4→ZMod N)(cutC:Fin 4→ZMod M)(η K a:ℝ)
    (readF readColumn:((Fin 4→ZMod N)×Fin 4)→List Read)(readC:((Fin 4→ZMod M)×Fin 4)→List Read)
    (Gin:ActualOldOrdinaryOriginalFineBank432 N Read)(z:ℂ):ActualOldOrdinaryOriginalFineBank432 M Read:=
  let S:=actualOldOrdinaryOriginalVariableColumnBank432 N M s.L (s.J-1) Vcolumn cutF readColumn a
  let H:=actualOldOrdinaryOriginalBandProjectionBank432 M (s::tail) Ustar cutC η K readC s.L a
  let KT:=actualOldOrdinaryOriginalCompressionKTBank432 s tail Vf Vcolumn Ustar cutF cutC η K a readF readColumn readC Gin z
  actualOldOrdinaryOriginalColorY432 S H KT z

def actualOldOrdinaryOriginalPairedStationaryResidual432
    (s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep)
    (Vf Vcolumn:((Fin 4→ZMod N)×Fin 4)→SU2)(Ustar:((Fin 4→ZMod M)×Fin 4)→SU2)
    (cutF:Fin 4→ZMod N)(cutC:Fin 4→ZMod M)(η K a:ℝ)
    (readF readColumn:((Fin 4→ZMod N)×Fin 4)→List Read)(readC:((Fin 4→ZMod M)×Fin 4)→List Read)
    (Gin:ActualOldOrdinaryOriginalFineBank432 N Read)(Gout:ActualOldOrdinaryOriginalFineBank432 M Read)(z:ℂ):ActualOldOrdinaryOriginalFineBank432 M Read:=
  let S:=actualOldOrdinaryOriginalVariableColumnBank432 N M s.L (s.J-1) Vcolumn cutF readColumn a
  let H:=actualOldOrdinaryOriginalBandProjectionBank432 M (s::tail) Ustar cutC η K readC s.L a
  let Zinv:=actualOldOrdinaryOriginalPairedInverse432 s tail Vf Vcolumn Ustar cutF cutC η K a readF readColumn readC Gin z
  actualOldOrdinaryOriginalStationaryResidualBank432 H (actualOldOrdinaryOriginalCoarseOutputCore432 S Zinv z) Gout

/-- The exact historical input graph inverse is the same finite occurrence object. -/
theorem actualOldOrdinaryOriginalPairedKTInverse432
    (s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep)
    (Vf Vcolumn:((Fin 4→ZMod N)×Fin 4)→SU2)(Ustar:((Fin 4→ZMod M)×Fin 4)→SU2)
    (cutF:Fin 4→ZMod N)(cutC:Fin 4→ZMod M)(η K a:ℝ)
    (readF readColumn:((Fin 4→ZMod N)×Fin 4)→List Read)(readC:((Fin 4→ZMod M)×Fin 4)→List Read)
    (Gin:ActualOldOrdinaryOriginalFineBank432 N Read)(z:ℂ):
    let S:=actualOldOrdinaryOriginalVariableColumnBank432 N M s.L (s.J-1) Vcolumn cutF readColumn a
    let P:=actualOldOrdinaryOriginalBandProjectionBank432 N tail Vf cutF η K readF 1 a
    let H:=actualOldOrdinaryOriginalBandProjectionBank432 M (s::tail) Ustar cutC η K readC s.L a
    let B:=actualOldOrdinaryOriginalColorStationaryB432 Gin P
    let Z:=actualOldOrdinaryOriginalPairedInverse432 s tail Vf Vcolumn Ustar cutF cutC η K a readF readColumn readC Gin z
    actualOldOrdinaryOriginalCompressionKTBank432 s tail Vf Vcolumn Ustar cutF cutC η K a readF readColumn readC Gin z =
      actualOldOrdinaryOriginalColorKT432 S P B H Z z :=rfl
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalPathRightRow432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalColorYExact432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalPairedKTInverse432
