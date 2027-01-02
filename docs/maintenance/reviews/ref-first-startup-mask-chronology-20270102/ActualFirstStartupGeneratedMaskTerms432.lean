import ActualFirstStartupMaskRefinement432
import ActualFirstFiniteTensorRootRoster432
import ActualFirstMixedStartupDifference432

/-! Actual numerical generated source payloads for each later
root/refinement stage. All values are the concrete physical
rooted tensor/route/null/cube workers, not their *next*
Taylor germ or arbitrary scalar callbacks. Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativePathEdit948
open scoped Classical BigOperators
variable {n:ℕ}[NeZero n]

/-- Actual generated scalar terms after the initial physical
F/C split. The finite source roster must use k=2 or3 for the
cubic/quartic branches; actual coefficient data comes from the
previous complete collected finite T0/C_j source. -/
inductive ActualFirstGeneratedStartupTerm432 (n:ℕ)
  | polynomial (x:Site n)(P:RawTopP432)
  | numbered {k:ℕ}(x:Site n)(P:RawTopP432)(g:Fin (k+1)→RawTopPathCurvatureArg432)
  | routeRemainder {k:ℕ}(x:Site n)(P:RawTopP432)(g:Fin (k+1)→RawTopPathCurvatureArg432)
  | small {k:ℕ}(x:Site n)(z:Fin (k+1)→LiftVector)
      (face:Fin (k+1)→ActualStationaryPlane)(T:(Fin (k+1)→Fin 3)→ℝ)
  | nullValue {k:ℕ}(x:Site n)(a:ActualRawTopNullShiftTicket432 k)
      (F:ActualRawTopNullPhysicalFaces432 a)(T:(Fin (k+1)→Fin 3)→ℝ)(canonical:Bool)
  | nullRouteRemainder {k:ℕ}(x:Site n)(a:ActualRawTopNullShiftTicket432 k)
      (F:ActualRawTopNullPhysicalFaces432 a)(T:(Fin (k+1)→Fin 3)→ℝ)
      (hLift:∀j,SameLift (actualRawTopNullCanonicalPath432 a j) (actualRawTopNullCubePath432 a j))
  | cubeWord {k:ℕ}(x:Site n)(slot:Fin (k+1))(z:Fin (k+1)→LiftVector)
      (face:Fin (k+1)→ActualStationaryPlane)(i j l:Fin 4)
      (q:ActualOldCubeCorrectionKey432)(T:(Fin (k+1)→Fin 3)→ℝ)
  | cubeRemainder {k:ℕ}(x:Site n)(slot:Fin (k+1))(z:Fin (k+1)→LiftVector)
      (face:Fin (k+1)→ActualStationaryPlane)(i j l:Fin 4)(hij:i<j)(hjl:j<l)
      (q:ActualOldCubeCorrectionKey432)(T:(Fin (k+1)→Fin 3)→ℝ)

def actualFirstGeneratedStartupValue432(U:Config n):ActualFirstGeneratedStartupTerm432 n→ℝ
  | .polynomial x P=>actualRawTopPolyValue432 U x P
  | .numbered x P g=>actualRawTopNumberedValue432 U x P g
  | .routeRemainder x P g=>actualRawTopRouteRegularRemainder432 U x P g
  | .small x z face T=>actualRawTopSmallTensorValue432 U x z face T
  | .nullValue x a F T canonical=>actualRawTopNullTicketValue432 a F
      (if canonical then actualRawTopNullCanonicalPath432 a else actualRawTopNullCubePath432 a) T U x
  | .nullRouteRemainder x a F T h=>actualRawTopNullPathRegularRemainder432 a F T h U x
  | .cubeWord x slot z face i j l q T=>actualRawTopNullCubeWordValue432 slot z face i j l q T U x
  | .cubeRemainder x slot z face i j l hij hjl q T=>
      actualRawTopNullCubeRegularRemainder432 slot z face i j l hij hjl q T U x

/-- Numerical support subset only. The immutable original
complete structural/negative/priority/owner reads must be
carried separately, never reconstructed by nonzero P.vars. -/
def actualFirstGeneratedStartupNumericReads432:
    ActualFirstGeneratedStartupTerm432 n→Finset (Link n)
  | .polynomial x P=>P.vars.biUnion (fun p=>
      (rawTopPathTagLiftedReads432 p.1).image (rawTopStoredPhysical432 x))
  | .numbered x P g=>Finset.univ.biUnion (fun j=>
      (rawTopPathTagLiftedReads432 (g j)).image (rawTopStoredPhysical432 x))
  | .routeRemainder x P g=>actualRawTopRouteCompleteReads432 x g
  | .small x z face T=>actualRawTopSmallTensorCompleteReads432 x z face
  | .nullValue x a F T canonical=>Finset.univ.biUnion (fun j=>
      (rawTopPathTagLiftedReads432 (actualRawTopNullAtom432 a F
        (if canonical then actualRawTopNullCanonicalPath432 a else actualRawTopNullCubePath432 a) j)).image
        (rawTopStoredPhysical432 x))
  | .nullRouteRemainder x a F T h=>actualRawTopNullCompleteReads432 x a F h
  | .cubeWord x slot z face i j l q T=>actualRawTopNullCubeCompleteReads432 x slot z face i j l q
  | .cubeRemainder x slot z face i j l hij hjl q T=>actualRawTopNullCubeCompleteReads432 x slot z face i j l q

/-- Each actual generated label keeps physical anchor,
source/numbered occurrence provenance and complete reads.
A mask uses exact physical good threshold tests only. -/
structure ActualFirstGeneratedStartupRecord432 (n:ℕ)[NeZero n](t:ℝ) where
  source:ActualFirstGeneratedStartupTerm432 n
  anchor:Site n
  mask:Finset (ActualFirstStartupGoodTest432 n t)
  completeRead:Finset (Link n)
  numericRead:actualFirstGeneratedStartupNumericReads432 source⊆completeRead

variable {t:ℝ}
def actualFirstGeneratedStartupExponent432(ζ:ℂ)
    (R:ActualFirstGeneratedStartupRecord432 n t)(U:Config n):ℂ:=
  -ζ*(actualFirstGeneratedStartupValue432 U R.source:ℂ)

/-- The original immutable complete read union of every
source in this actual rewrite group plus all new proof-fill,
guard and owner reads. Use this before original graph join. -/
def actualFirstGeneratedRewriteReads432 {A:Type}(keep:Finset A)
    (old:A→ActualFirstGeneratedStartupRecord432 n t)(extra:Finset (Link n)):Finset (Link n):=
  keep.biUnion (fun i=>(old i).completeRead)∪extra

/-- Each chronological attachment is the OLD inherited
generated term, with both old and new tests and their
complete actual reads. A new source value is never evaluated
on failure of the new mask. Numbered id and stage kept by
the enclosing actual selected roster (not a new seed). -/
structure ActualFirstGeneratedStartupAttachment432(n:ℕ)[NeZero n](t:ℝ) where
  inherited:ActualFirstGeneratedStartupRecord432 n t
  newMask:Finset (ActualFirstStartupGoodTest432 n t)
  masksNested:inherited.mask⊆newMask
  completeRead:Finset (Link n)
  readContains:inherited.completeRead⊆completeRead

def actualFirstGeneratedStartupAttachmentExponent432(ζ:ℂ)(U:Config n)
    (R:ActualFirstGeneratedStartupAttachment432 n t):ℂ:=
  actualFirstStartupMaskAttachment432 U R.inherited.mask R.newMask
    (actualFirstGeneratedStartupExponent432 ζ R.inherited)

/-- Exact selected original generated attachment list enters
the same original merged K selectedDifferenceExponent,
alongside initial raw F/C mask-difference attachments. No
extra cutoff or original compulsory reserve. -/
def actualFirstGeneratedStartupAttachmentList432 {K:Type}(ζ:ℂ)(U:Config n)
    (selected:K→List (ActualFirstGeneratedStartupAttachment432 n t))(i:K):List ℂ:=
  (selected i).map (actualFirstGeneratedStartupAttachmentExponent432 ζ U)

end Step17Source.Occupied.Marked
