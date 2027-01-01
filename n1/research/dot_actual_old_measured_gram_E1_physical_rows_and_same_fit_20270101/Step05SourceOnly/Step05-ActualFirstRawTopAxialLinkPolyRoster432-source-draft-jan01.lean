import Step05ActualFirstRawTopKeptResidualPolynomial432

/-! Actual F polynomial link input roster: every possible
stored read from the true literal F ticket receives its
actual common-hull axial path loop. Defaults outside this
finite read set are only numerical polynomial placeholders,
not independent physical values or a modified gauge law. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativePathEdit948
variable {n:ℕ}[NeZero n]

structure ActualRawTopAxialReadRoster432
    (origin:Site n)(reads:Finset (Link n)) where
  nodeRoute:Site n→List Step
  rootRoute:nodeRoute origin=[]
  baseEnd:∀e∈reads,endSigned origin (nodeRoute e.1)=e.1
  endEnd:∀e∈reads,endSigned origin (nodeRoute (advance e.1 e.2))=advance e.1 e.2
  sameLift:∀e∈reads,SameLift (nodeRoute e.1++[.inl e.2])
    (nodeRoute (advance e.1 e.2))

def actualRawTopAxialReadPolynomial432{origin:Site n}{reads:Finset(Link n)}
    (R:ActualRawTopAxialReadRoster432 origin reads)(e:Link n):RawTopQ432:=by
  classical
  exact if h:e∈reads then rawTopPathTaggedAxialLinkPoly432
    (R.nodeRoute e.1) (R.nodeRoute (advance e.1 e.2)) e.2 (R.sameLift e h)
  else rawTopPone432

def actualRawTopFPolynomial432(row:ActualOrdinaryRowConstants)
    (origin x:Site n)(J:HistTwo)(q:ActualOldTopKeptResidualKey432)
    (R:ActualRawTopAxialReadRoster432 origin (actualOldTopKeptResidualKeyReads432 x J q)):
    RawTopP432:=
  rawTopPKeptResidual432 (actualRawTopAxialReadPolynomial432 R) row x J q

/-- Every generated axial loop is the actual native gauge-
transformed stored edge, with its true two node routes. -/
theorem actualRawTopAxialReadGroup432
    (U:Config n){origin:Site n}{reads:Finset(Link n)}
    (R:ActualRawTopAxialReadRoster432 origin reads)(e:Link n)(h:e∈reads):
    (((rawTopAxialChainFactors432 (rawTopSameLiftChain432
       (R.nodeRoute e.1++[.inl e.2]) (R.nodeRoute (advance e.1 e.2))
       (R.sameLift e h))).map rawTopCanonicalSquareTag432).map
      (rawTopCanonicalSquareValue432 U origin)).prod=
      signedTransport U origin (R.nodeRoute e.1)*U e*
        (signedTransport U origin (R.nodeRoute (advance e.1 e.2)))⁻¹:=by
  rw [rawTopPathTaggedAxialLinkExact432,R.baseEnd e h]

end Step17Source.Occupied.Marked
