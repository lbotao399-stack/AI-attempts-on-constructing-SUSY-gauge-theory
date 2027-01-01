import Step05ActualRawTopPathTaggedAxialPolynomial432
import B7ActualOldTopKeptResidualLabels432

/-! Direct degree-four polynomial emitter of the literal original
uncut top F key. Every operation matches the actual indexed cube
or ordered route-edit ticket. Input is the true generated axial
stored-link polynomial on its complete read hull, not an arbitrary
physical new field or unregistered short coefficient. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948
  XuGap.ActualMicroscopicRowsU01
open scoped BigOperators

abbrev RawTopP432:=MvPolynomial (RawTopPathCurvatureArg432×Fin 3) ℝ
abbrev RawTopQ432:=RawTopQuat432 RawTopP432

def rawTopPzero432:RawTopQ432:=⟨0,fun _=>0⟩
def rawTopPone432:RawTopQ432:=⟨1,fun _=>0⟩
def rawTopPsub432(a b:RawTopQ432):RawTopQ432:=⟨a.scalar-b.scalar,fun i=>a.v i-b.v i⟩
def rawTopPneg432(a:RawTopQ432):RawTopQ432:=⟨-a.scalar,fun i=>-a.v i⟩
def rawTopPmul432(a b:RawTopQ432):RawTopQ432:=
  rawTopQuatPolyCut432 (rawTopQuatMul432 a b)
def rawTopPlie432(a:RawTopQ432):RawTopQ432:=⟨0,a.v⟩
def rawTopPconj432(a:RawTopQ432):RawTopQ432:=rawTopQuatConj432 a
def rawTopPad432(a b:RawTopQ432):RawTopQ432:=
  rawTopPmul432 (rawTopPmul432 a b) (rawTopPconj432 a)

variable {n:ℕ}[NeZero n]
variable (Q:Link n→RawTopQ432)

def rawTopPStep432(x:Site n):Step→RawTopQ432
  | .inl i=>Q (x,i)
  | .inr i=>rawTopPconj432 (Q (retreat x i,i))

def rawTopPRoute432:Site n→List Step→RawTopQ432
  | _,[]=>rawTopPone432
  | x,s::p=>rawTopPmul432 (rawTopPStep432 Q x s)
      (rawTopPRoute432 (stepEnd x s) p)

def rawTopPFace432(x:Site n)(i j:Fin 4):RawTopQ432:=
  rawTopPRoute432 Q x [.inl i,.inl j,.inr i,.inr j]

def rawTopPCubeTransport432(x:Site n)(i j k:Fin 4):RawTopQ432:=
  rawTopPad432 (Q (x,i)) (rawTopPFace432 Q (advance x i) j k)

def rawTopPCubeHigherTicket432(a b c:RawTopQ432)(w:Fin 4):RawTopQ432:=
  let A:=rawTopPsub432 a rawTopPone432
  let B:=rawTopPsub432 b rawTopPone432
  let C:=rawTopPsub432 c rawTopPone432
  ![rawTopPmul432 A B,rawTopPmul432 A C,rawTopPmul432 B C,
    rawTopPmul432 (rawTopPmul432 A B) C] w

/-- Exact same four signed higher-product slots on each of
the actual two three-factor cube products. Note RIGHT sign
negative, LEFT positive for the alternating curvature row. -/
def rawTopPCubeCorrection432(x:Site n)(i j k:Fin 4)(w:ActualOldCubeCorrectionKey432):RawTopQ432:=
  if w.1 then rawTopPneg432 (rawTopPCubeHigherTicket432
    (rawTopPCubeTransport432 Q x i j k)
    (rawTopPFace432 Q x i k)
    (rawTopPCubeTransport432 Q x k i j) w.2)
  else rawTopPCubeHigherTicket432
    (rawTopPFace432 Q x i j)
    (rawTopPCubeTransport432 Q x j i k)
    (rawTopPFace432 Q x j k) w.2

def rawTopPCubeRemainder432(row:ActualOrdinaryRowConstants)
    (x:Site n)(J:HistTwo)(a:Fin 3)(q:ActualOldTopCubeConvolutionKey432):RawTopP432:=
  let route:=actualOldTopCubeConvolutionRoute432 q
  let y:=endSigned x route
  let axes:=actualOldTopCubeAxes432 q.I
  rawTopPolyCut432 (MvPolynomial.C (actualOldTopCubeConvolutionCoeff432 row J q)*
    (rawTopPad432 (rawTopPRoute432 Q x route)
      (rawTopPlie432 (rawTopPCubeCorrection432 Q y (axes 0) (axes 1) (axes 2) q.word))).v a)

/-- Same literal old/new edit groups and two split products,
with Q'=new old^-1, B=Ad(old) leaf. No aggregate signed sum
substituted for this individual original numerical ticket. -/
def rawTopPRouteTicket432(x:Site n)(K:RawTopQ432)(ticket:ActualOldTopRouteTicket432):RawTopQ432:=
  let old:=rawTopPRoute432 Q x ticket.p
  let new:=rawTopPRoute432 Q x ticket.q
  let Q':=rawTopPmul432 new (rawTopPconj432 old)
  let B:=rawTopPad432 old K
  if ticket.firstTerm then rawTopPmul432 B (rawTopPsub432 (rawTopPconj432 Q') rawTopPone432)
  else rawTopPmul432 (rawTopPmul432 (rawTopPsub432 Q' rawTopPone432) B) (rawTopPconj432 Q')

def rawTopPRouteRemainder432(row:ActualOrdinaryRowConstants)
    (x:Site n)(J:HistTwo)(a:Fin 3)(q:ActualOldTopPhiLeafKey432)
    (ticket:ActualOldTopRouteTicket432):RawTopP432:=
  let y:=endSigned x (actualOldTopPhiLeafCanonical432 q)
  let K:=rawTopPlie432 (rawTopPFace432 Q y (orderedFaceAxis q.J' 0) (orderedFaceAxis q.J' 1))
  rawTopPolyCut432 (MvPolynomial.C (actualOldTopPhiLeafCoeff432 row J q)*
    (rawTopPRouteTicket432 Q x K ticket).v a)

def rawTopPRemainder432(row:ActualOrdinaryRowConstants)
    (x:Site n)(J:HistTwo)(a:Fin 3):ActualOldTopRemainderKey432→RawTopP432
  | .cube q=>rawTopPCubeRemainder432 Q row x J a q
  | .route q i=>rawTopPRouteRemainder432 Q row x J a q (actualOldTopRouteKeyTicket432 q i)

/-- Actual original F scalar: entire local r⁴, cross, ordered
square. Scalar chord² is 2−2 ReTrace/2 in this native
quaternion representation, exact polynomial. -/
def rawTopPKeptResidual432(row:ActualOrdinaryRowConstants)
    (x:Site n)(J:HistTwo):ActualOldTopKeptResidualKey432→RawTopP432
  | .localQuartic=>
    let P:=rawTopPFace432 Q x (orderedFaceAxis J 0) (orderedFaceAxis J 1)
    rawTopPolyCut432 (MvPolynomial.C ((1-row.cdfine)/8)*(2-2*P.scalar)^2)
  | .cross q=>
    let P:=rawTopPFace432 Q x (orderedFaceAxis J 0) (orderedFaceAxis J 1)
    rawTopPolyCut432 (MvPolynomial.C (-Real.sqrt (1-row.cdfine))*
      ∑ a:Fin 3,P.v a*rawTopPRemainder432 Q row x J a q)
  | .square q q'=>
    rawTopPolyCut432 (MvPolynomial.C (-1/2:ℝ)*
      ∑ a:Fin 3,rawTopPRemainder432 Q row x J a q*
        rawTopPRemainder432 Q row x J a q')

end Step17Source.Occupied.Marked
