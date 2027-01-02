import ActualOldOrdinaryOriginalCompressionPaths432
import ActualOldOrdinaryOriginalBandProjectionBank432
import ActualOldOrdinaryOriginalContourCorrectorBank432
import ActualOldOrdinaryOriginalGroupedEnd432
/-! Literal historical ActualOccupiedOrdinaryPhysicalNeumann432 and
ActualOccupiedCountableCorrectedCompression432. Same physical S,P,H,
original stationary B=1+(1-P)Gin P, raw Gram times actual corrector,
flat has zero-wave and Gin.scale 0 without deleting labels. Corrected
inverse extends exact original negative grouped residual, no second AP.
No numerical Neumann claim in these source constructors. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators
set_option maxHeartbeats 1800000
attribute [local instance] Classical.propDecidable
variable {N M:ℕ}{Read:Type}
abbrev ActualOldOrdinaryOriginalFineBank432(N:ℕ)(Read:Type):=
  ActualCountableColorPath (ActualOldOrdinaryOriginalNativeSpin432 N) (ActualOldOrdinaryOriginalNativeSpin432 N) Read

def actualOldOrdinaryOriginalColorStationaryC432(G P:ActualOldOrdinaryOriginalFineBank432 N Read):=
  ((ActualCountableColorPath.one.add (P.scale (-1))).mul G).mul P

def actualOldOrdinaryOriginalColorStationaryB432(G P:ActualOldOrdinaryOriginalFineBank432 N Read):=
  ActualCountableColorPath.one.add (actualOldOrdinaryOriginalColorStationaryC432 G P)

def actualOldOrdinaryOriginalCompressionProduct432
    (S:ActualCountableColorPath (ActualOldOrdinaryOriginalNativeSpin432 N) (ActualOldOrdinaryOriginalNativeSpin432 M) Read)
    (P G:ActualOldOrdinaryOriginalFineBank432 N Read)(H:ActualOldOrdinaryOriginalFineBank432 M Read)
    (z ζ:ℂ)(A:ActualCountableColorPath (ActualOldOrdinaryOriginalCompression432 N M) (ActualOldOrdinaryOriginalCompression432 N M) Read):=
    ((actualOldOrdinaryOriginalColorGram432 S P (actualOldOrdinaryOriginalColorStationaryB432 G P) H z).add
      (ActualCountableColorPath.one.scale (-ζ))).mul A

structure ActualOldOrdinaryOriginalCompressionPaired432(I:Type)(Read:Type) where
  raw:ActualCountableColorPath I I Read
  flat:ActualCountableColorPath I I Read
  shape:∀i j,raw.Path i j≃flat.Path i j
  sameLift:∀i j p,raw.lift i j p=flat.lift i j (shape i j p)

def actualOldOrdinaryOriginalCompressionResidual432
    (F:ActualOldOrdinaryOriginalCompressionPaired432 (ActualOldOrdinaryOriginalCompression432 N M) Read)
    (L:ℕ)(U:((Fin 4→ZMod N)×Fin 4)→SU2)
    (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ):=
  (actualOldOrdinaryOriginalGroupedEnd432 N F.raw F.flat F.shape (actualOldOrdinaryOriginalContourFineSite432 N M L)
    U readF a).scale (-1)

def actualOldOrdinaryOriginalCompressionInverse432
    (A E:ActualCountableColorPath (ActualOldOrdinaryOriginalCompression432 N M) (ActualOldOrdinaryOriginalCompression432 N M) Read):=
  A.mul (ActualCountableColorPath.series (fun _=>1) (ActualCountableColorPath.pow E))

theorem actualOldOrdinaryOriginalCompressionResidualExact432
    (F:ActualOldOrdinaryOriginalCompressionPaired432 (ActualOldOrdinaryOriginalCompression432 N M) Read)
    (L:ℕ)(U:((Fin 4→ZMod N)×Fin 4)→SU2)
    (readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ)
    (i j:ActualOldOrdinaryOriginalCompression432 N M)(p:F.raw.Path i j):
    (actualOldOrdinaryOriginalCompressionResidual432 F L U readF a).coeff i j p=
      F.flat.coeff i j (F.shape i j p)*adMatrix (actualOldOrdinaryOriginalPathTransport432 N U
        (actualOldOrdinaryOriginalContourFineSite432 N M L i) (canonicalRoute (F.raw.lift i j p)))-F.raw.coeff i j p:=by
  unfold actualOldOrdinaryOriginalCompressionResidual432 ActualCountableColorPath.scale actualOldOrdinaryOriginalGroupedEnd432
  dsimp only []
  rw [neg_one_smul,neg_sub]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalCompressionResidualExact432
