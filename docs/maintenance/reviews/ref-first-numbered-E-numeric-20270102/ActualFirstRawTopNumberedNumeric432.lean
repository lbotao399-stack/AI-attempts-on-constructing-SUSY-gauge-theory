import ActualFirstRawTopCAndTensor432
import ActualFirstHardFineWilsonTopNumericalRole432
import Step05ActualFirstRawTopNullShiftTickets432
import B7ActualOldTopPhiCubeConvolution432
import Step05ActualRawTopGeneratedTagReads432

/-! Actual numerical entries PRIOR to assigning the original
numbered regular E list. Exact F Taylor remainder and signed
atom map; exact route-re-root remainder; actual null ticket
covariant difference and complete eight-word physical cube
correction. Only on true admitted same-hull analytic branch.
Original whole short/tail/owner registration still required. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948
  XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
variable {n:ℕ}[NeZero n]

def actualRawTopPolyValue432(U:Config n)(x:Site n)(P:RawTopP432):ℝ:=
  MvPolynomial.eval (rawTopPathCurvatureValues432 U x) P

def actualFirstRawFRegularRemainder432(row:ActualOrdinaryRowConstants)
    (ζ:ℂ)(U:Config n)(origin x:Site n)(J:HistTwo)(q:ActualOldTopKeptResidualKey432)
    (R:ActualRawTopAxialReadRoster432 origin (actualOldTopKeptResidualKeyReads432 x J q)):ℂ:=
  -ζ*(1/384:ℂ)*((actualOldTopKeptResidualKeyValue432 row U x J q-
    actualRawTopPolyValue432 U origin (actualRawTopFPolynomial432 row origin x J q)):ℝ)

/-- Signed physical map of each independent raw F curvature atom
(invariant color components untouched). The actual root is the
physical affine root; relative face prefix and sign exactly
as for literal H-transformed classical C records. -/
def actualRawTopAtomPlane432(a:RawTopPathCurvatureArg432):ActualStationaryPlane:=
  ⟨(a.i,a.j),a.ordered⟩
def actualRawTopSignedAtom432(h:ActualStationaryHChannel)
    (a:RawTopPathCurvatureArg432):RawTopPathCurvatureArg432:=
  let p:=actualStationaryPlaneMap h.1 (actualRawTopAtomPlane432 a)
  ⟨a.route.map (actualClassicalHStep432 h)++
    actualClassicalHFacePrefix432 h (actualRawTopAtomPlane432 a),
    p.val.1,p.val.2,p.property⟩

def actualRawTopSignedPolynomial432(h:ActualStationaryHChannel)(P:RawTopP432):RawTopP432:=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun p=>
    MvPolynomial.C (actualClassicalHFaceSign432 h (actualRawTopAtomPlane432 p.1))*
      MvPolynomial.X (actualRawTopSignedAtom432 h p.1,p.2)) P

/-- Actual F residual polynomial with channel weight ONCE.
C records already have H weight; they are not processed again. -/
def actualRawTopWeightedSignedFPoly432(h:ActualStationaryHChannel)(P:RawTopP432):RawTopP432:=
  MvPolynomial.C (1/384:ℝ)*actualRawTopSignedPolynomial432 h P

/-- Full original invariant numbered geometry value before
reroot; coefficient multiplicity already accounted once. -/
def actualRawTopNumberedValue432 {k:ℕ}(U:Config n)(x:Site n)
    (P:RawTopP432)(g:Fin (k+1)→RawTopPathCurvatureArg432):ℝ:=
  ∑c:Fin (k+1)→Fin 3,actualRawTopNumberedTensor432 P g c*
    ∏j:Fin (k+1),rawTopPathCurvatureValues432 U x (g j,c j)

/-- True whole geometry route remainder, evaluated at old
origin and actual last physical face. The generated polynomial
already includes its cubic induced quartic, so what remains
is degree at least five on the same analytic hull. -/
def actualRawTopRouteRegularRemainder432 {k:ℕ}(U:Config n)(x:Site n)
    (P:RawTopP432)(g:Fin (k+1)→RawTopPathCurvatureArg432):ℝ:=
  actualRawTopNumberedValue432 U x P g-
    actualRawTopPolyValue432 U (endSigned x (g (Fin.last k)).route)
      (actualRawTopCanonicalizedCompleteTensor432 P g)

/-- A degree-two face type on a null ticket is converted to
its actual sorted positive axes, with exact type receipt. -/
structure ActualRawTopNullPhysicalFaces432 {k:ℕ}(a:ActualRawTopNullShiftTicket432 k) where
  face:Fin (k+1)→ActualStationaryPlane
  exactType:∀j,(a.outputTypes j)={(face j).val.1,(face j).val.2}

/-- For a dependent shifted ticket old origin is +unit from
common unshifted origin; prefix is -originShift. For every
slot the complete old path must be transported by this prefix,
not just its final face. -/
def actualRawTopNullCanonicalPath432 {k:ℕ}(a:ActualRawTopNullShiftTicket432 k)(j:Fin (k+1)):List Step:=
  canonicalRoute (fun μ=>-a.originShift μ)++canonicalRoute (a.oldAnchorPosition j)

/-- Original canonical common unshifted path, then append
+axis only to the active shifted cube slot. -/
def actualRawTopNullCubePath432 {k:ℕ}(a:ActualRawTopNullShiftTicket432 k)(j:Fin (k+1)):List Step:=
  canonicalRoute (Fin.lastCases 0 (fun i μ=>a.z (i,μ)) j)++
    if a.shifted && decide (j=rawTopNullPhysicalSlot432 k a.slot)
    then [.inl a.axis] else []

def actualRawTopNullAtom432 {k:ℕ}(a:ActualRawTopNullShiftTicket432 k)
    (F:ActualRawTopNullPhysicalFaces432 a)(path:Fin (k+1)→List Step)(j:Fin (k+1)):RawTopPathCurvatureArg432:=
  ⟨path j,(F.face j).val.1,(F.face j).val.2,(F.face j).property⟩

def actualRawTopNullTicketValue432 {k:ℕ}(a:ActualRawTopNullShiftTicket432 k)
    (F:ActualRawTopNullPhysicalFaces432 a)(path:Fin (k+1)→List Step)
    (T:(Fin (k+1)→Fin 3)→ℝ)(U:Config n)(x:Site n):ℝ:=
  a.sign*∑c:Fin (k+1)→Fin 3,T c*
    ∏j:Fin (k+1),rawTopPathCurvatureValues432 U x (actualRawTopNullAtom432 a F path j,c j)

/-- Complete physical null-route correction through degree
four. The two true paths have equal LIFT, not just endpoint.
Subtract this polynomial from full actual numerical difference
for the genuine regular higher-order numbered term. -/
def actualRawTopNullPathDeltaPoly432 {k:ℕ}(a:ActualRawTopNullShiftTicket432 k)
    (F:ActualRawTopNullPhysicalFaces432 a)(T:(Fin (k+1)→Fin 3)→ℝ)
    (hLift:∀j,SameLift (actualRawTopNullCanonicalPath432 a j) (actualRawTopNullCubePath432 a j)):RawTopP432:=
  let C:=fun j=>actualRawTopNullAtom432 a F (actualRawTopNullCubePath432 a) j
  let Q:=fun j=>rawTopPathTaggedSameLiftPoly432 _ _ (hLift j)
  rawTopPolyCut432 (MvPolynomial.C a.sign*∑c:Fin (k+1)→Fin 3,MvPolynomial.C (T c)*
    ((∏j:Fin (k+1),(rawTopPad432 (Q j) (rawTopPlie432 (rawTopCurvaturePoly432 (C j) true))).v (c j))-
      ∏j:Fin (k+1),MvPolynomial.X (C j,c j)))

def actualRawTopNullPathRegularRemainder432 {k:ℕ}(a:ActualRawTopNullShiftTicket432 k)
    (F:ActualRawTopNullPhysicalFaces432 a)(T:(Fin (k+1)→Fin 3)→ℝ)
    (hLift:∀j,SameLift (actualRawTopNullCanonicalPath432 a j) (actualRawTopNullCubePath432 a j))
    (U:Config n)(x:Site n):ℝ:=
  actualRawTopNullTicketValue432 a F (actualRawTopNullCanonicalPath432 a) T U x-
  actualRawTopNullTicketValue432 a F (actualRawTopNullCubePath432 a) T U x-
  actualRawTopPolyValue432 U x (actualRawTopNullPathDeltaPoly432 a F T hLift)

/-- Entire actual covariant Bianchi word at active cube site,
in the original signed eight-word order. Other slots are the
literal same canonical curvature factors, including repeats.
The cube donor supplies the identity for the six signed
shifted/unshifted derivatives. -/
def actualRawTopNullCubeWordValue432 {k:ℕ}
    (slot:Fin (k+1))(z:Fin (k+1)→LiftVector)(face:Fin (k+1)→ActualStationaryPlane)
    (i j l:Fin 4)(q:ActualOldCubeCorrectionKey432)
    (T:(Fin (k+1)→Fin 3)→ℝ)(U:Config n)(x:Site n):ℝ:=
  let R:=canonicalRoute (z slot)
  let y:=endSigned x R
  ∑c:Fin (k+1)→Fin 3,T c*
    (∑b:Fin 3,adjColor (signedTransport U x R) (c slot) b*
      actualOldCubeCorrectionTerm432 U y i j l b q)*
    ∏a∈(Finset.univ:Finset (Fin (k+1))).erase slot,
      rawTopPathCurvatureValues432 U x
        (⟨canonicalRoute (z a),(face a).val.1,(face a).val.2,(face a).property⟩,c a)


/-- Every cube atom is expressed in the SAME common root,
including actual forward transport on shifted faces. -/
def actualRawTopCubeFacePoly432 (pre:List Step)(i j:Fin 4)(h:i<j):RawTopQ432:=
  rawTopCurvaturePoly432 ⟨pre,i,j,h⟩ true

def actualRawTopNullCubeWordPoly432 {k:ℕ}
    (slot:Fin (k+1))(z:Fin (k+1)→LiftVector)(face:Fin (k+1)→ActualStationaryPlane)
    (i j l:Fin 4)(hij:i<j)(hjl:j<l)(q:ActualOldCubeCorrectionKey432)
    (T:(Fin (k+1)→Fin 3)→ℝ):RawTopP432:=
  let R:=canonicalRoute (z slot)
  let hil:=lt_trans hij hjl
  let H:=if q.1 then
    rawTopPneg432 (rawTopPCubeHigherTicket432
      (actualRawTopCubeFacePoly432 (R++[.inl i]) j l hjl)
      (actualRawTopCubeFacePoly432 R i l hil)
      (actualRawTopCubeFacePoly432 (R++[.inl l]) i j hij) q.2)
    else rawTopPCubeHigherTicket432
      (actualRawTopCubeFacePoly432 R i j hij)
      (actualRawTopCubeFacePoly432 (R++[.inl j]) i l hil)
      (actualRawTopCubeFacePoly432 R j l hjl) q.2
  rawTopPolyCut432 (∑c:Fin (k+1)→Fin 3,MvPolynomial.C (T c)*H.v (c slot)*
    ∏a∈(Finset.univ:Finset (Fin (k+1))).erase slot,MvPolynomial.X
      (⟨canonicalRoute (z a),(face a).val.1,(face a).val.2,(face a).property⟩,c a))

/-- True regular physical cube residue after removing its
actual quartic polynomial. For the degree-four null bank
the polynomial is zero (minimum total degree five). -/
def actualRawTopNullCubeRegularRemainder432 {k:ℕ}
    (slot:Fin (k+1))(z:Fin (k+1)→LiftVector)(face:Fin (k+1)→ActualStationaryPlane)
    (i j l:Fin 4)(hij:i<j)(hjl:j<l)(q:ActualOldCubeCorrectionKey432)
    (T:(Fin (k+1)→Fin 3)→ℝ)(U:Config n)(x:Site n):ℝ:=
  actualRawTopNullCubeWordValue432 slot z face i j l q T U x-
  actualRawTopPolyValue432 U x (actualRawTopNullCubeWordPoly432 slot z face i j l hij hjl q T)


/-- All original F reads, axial node paths and *generated*
same-lift swap tag reads, not merely nonzero polynomial vars. -/
def actualRawTopFCompleteReads432 {o:Site n}{read:Finset (Link n)}
    (R:ActualRawTopAxialReadRoster432 o read):Finset (Link n):=by
  classical
  exact read∪read.attach.biUnion (fun e=>
    (rawTopPhysicalStoredPath432 o (R.nodeRoute e.val.1)).toFinset∪
    (rawTopPhysicalStoredPath432 o (R.nodeRoute (advance e.val.1 e.val.2))).toFinset∪
    (rawTopGeneratedTagLiftedReads432 (R.nodeRoute e.val.1++[.inl e.val.2])
      (R.nodeRoute (advance e.val.1 e.val.2)) (R.sameLift e.val e.property)).image
      (rawTopStoredPhysical432 o))

def actualRawTopRouteCompleteReads432 {k:ℕ}(x:Site n)
    (g:Fin (k+1)→RawTopPathCurvatureArg432):Finset (Link n):=by
  classical
  let y:=endSigned x (g (Fin.last k)).route
  exact Finset.univ.biUnion (fun j:Fin (k+1)=>
    (rawTopPathTagLiftedReads432 (g j)).image (rawTopStoredPhysical432 x)∪
    (rawTopPathTagLiftedReads432 (actualRawTopCanonicalArg432 g (actualRawTopReRootLift432 g) j)).image
      (rawTopStoredPhysical432 y)∪
    (rawTopGeneratedTagLiftedReads432 (actualRawTopReRootRoute432 g j)
      (canonicalRoute (actualRawTopReRootLift432 g j)) (actualRawTopReRootSameLift432 g j)).image
      (rawTopStoredPhysical432 y))

def actualRawTopNullCompleteReads432 {k:ℕ}(x:Site n)
    (a:ActualRawTopNullShiftTicket432 k)(F:ActualRawTopNullPhysicalFaces432 a)
    (hLift:∀j,SameLift (actualRawTopNullCanonicalPath432 a j) (actualRawTopNullCubePath432 a j)):
    Finset (Link n):=by
  classical
  exact Finset.univ.biUnion (fun j:Fin (k+1)=>
    (rawTopPathTagLiftedReads432 (actualRawTopNullAtom432 a F (actualRawTopNullCanonicalPath432 a) j)).image
      (rawTopStoredPhysical432 x)∪
    (rawTopPathTagLiftedReads432 (actualRawTopNullAtom432 a F (actualRawTopNullCubePath432 a) j)).image
      (rawTopStoredPhysical432 x)∪
    (rawTopGeneratedTagLiftedReads432 (actualRawTopNullCanonicalPath432 a j)
      (actualRawTopNullCubePath432 a j) (hLift j)).image (rawTopStoredPhysical432 x))

def actualRawTopNullCubeCompleteReads432 {k:ℕ}
    (x:Site n)(slot:Fin (k+1))(z:Fin (k+1)→LiftVector)
    (face:Fin (k+1)→ActualStationaryPlane)(i j l:Fin 4)
    (q:ActualOldCubeCorrectionKey432):Finset (Link n):=by
  classical
  let R:=canonicalRoute (z slot)
  let y:=endSigned x R
  exact (rawTopPhysicalStoredPath432 x R).toFinset∪
    actualOldCubeCorrectionReadRoster432 y i j l q∪
    (Finset.univ.erase slot).biUnion (fun a=>
      (rawTopPathTagLiftedReads432
        ⟨canonicalRoute (z a),(face a).val.1,(face a).val.2,(face a).property⟩).image
        (rawTopStoredPhysical432 x))


/-- Full nonlinear retained small tensor T0, not its leading
Taylor monomial in link logs. Its coefficient is the actual
coupled lift of the detected physical short tensor. -/
def actualRawTopSmallTensorValue432 {k:ℕ}
    (U:Config n)(x:Site n)(z:Fin (k+1)→LiftVector)
    (face:Fin (k+1)→ActualStationaryPlane)(T:(Fin (k+1)→Fin 3)→ℝ):ℝ:=
  ∑c:Fin (k+1)→Fin 3,T c*
    ∏j:Fin (k+1),rawTopPathCurvatureValues432 U x
      (⟨canonicalRoute (z j),(face j).val.1,(face j).val.2,(face j).property⟩,c j)

def actualRawTopSmallTensorCompleteReads432 {k:ℕ}
    (x:Site n)(z:Fin (k+1)→LiftVector)(face:Fin (k+1)→ActualStationaryPlane):
    Finset (Link n):=by
  classical
  exact Finset.univ.biUnion (fun j:Fin (k+1)=>
    (rawTopPathTagLiftedReads432
      ⟨canonicalRoute (z j),(face j).val.1,(face j).val.2,(face j).property⟩).image
        (rawTopStoredPhysical432 x))

/-- Exact original mask split, one genuine good old domain;
the full numerical coefficient, not its polynomial germ,
is retained in the failed attachment. -/
def actualRawTopMaskSplit432(old common:Bool)(F:ℝ):ℝ×ℝ :=
  ((if common then F else 0),(if old && !common then F else 0))

theorem actualRawTopMaskSplit_sum432(old common:Bool)(F:ℝ)
    (h:common=true→old=true):
    (actualRawTopMaskSplit432 old common F).1+
      (actualRawTopMaskSplit432 old common F).2=(if old then F else 0):=by
  cases old <;> cases common <;> simp_all [actualRawTopMaskSplit432]

end Step17Source.Occupied.Marked
