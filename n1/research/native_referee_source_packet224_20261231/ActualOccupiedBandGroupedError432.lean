import ActualOccupiedRegularBandSymbolAndPath432
import OriginalActualCountableSandwichPath851

/-! Actual Bands §3 / Integrand §2 bounded curvature correction for
the square of the transported free involution. A literal pair of
Fourier displacement and coordinate-order paths supplies ONE grouped
difference of color transports, before absolute value or smooth cap.
No subtraction of the absolute raw matrix product; actual AP sign
and actual path support retained. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open OriginalActualCompletePathMatrix948
open Matrix
open scoped BigOperators Matrix
variable {N:ℕ+}

abbrev ActualOccupiedTwoBandPaths:=ActualOccupiedFourierPath×ActualOccupiedFourierPath

def actualBandTotalLift (p:ActualOccupiedTwoBandPaths):LiftVector:=
  fun i=>p.1.1 i+p.2.1 i

def actualBandJoinedRoute (p:ActualOccupiedTwoBandPaths):List XuGap.ActualNativeSignedRootedPredictor851.Step:=
  actualOccupiedOrderedRoute p.1.1 p.1.2++actualOccupiedOrderedRoute p.2.1 p.2.2

def actualBandComparisonRoute (p:ActualOccupiedTwoBandPaths):List XuGap.ActualNativeSignedRootedPredictor851.Step:=
  canonicalRoute (actualBandTotalLift p)

/-- The complete pre-absolute difference of actual adjoint color
transports at the same lifted endpoint. Includes all matrix entry
color contractions intrinsically through the adjoint product. -/
def actualBandColorDifference (U:Paper.GaugeField N)(x:Paper.Lattice N)
    (p:ActualOccupiedTwoBandPaths):Matrix (Fin 3) (Fin 3) ℂ:=
  Paper.adjoint (actualOccupiedPaperTransport U x (actualBandJoinedRoute p))-
  Paper.adjoint (actualOccupiedPaperTransport U x (actualBandComparisonRoute p))

def actualBandColorHSsq (A:Matrix (Fin 3) (Fin 3) ℂ):ℝ:=
  ∑a,∑b,‖A a b‖^2

/-- Cut at size η(1+d)^2 with one fixed dimension/path constant K.
Actual protected plaquette cap supplies the unchanged region, and
the cut derivative is smooth for strictly positive η,K. -/
def actualBandDifferenceScale (η K:ℝ)(p:ActualOccupiedTwoBandPaths):ℝ:=
  (K*η*(1+(actualBandJoinedRoute p).length)^2)^2

def actualBandCappedDifference (U:Paper.GaugeField N)(x:Paper.Lattice N)
    (η K:ℝ)(p:ActualOccupiedTwoBandPaths):Matrix (Fin 3) (Fin 3) ℂ:=
  let A:=actualBandColorDifference U x p
  (actualBareBlockProfile (actualBandColorHSsq A/actualBandDifferenceScale η K p):ℂ) • A

theorem actualBandCappedDifference_exact (U:Paper.GaugeField N)(x:Paper.Lattice N)
    (η K:ℝ)(p:ActualOccupiedTwoBandPaths)
    (hs:0<actualBandDifferenceScale η K p)
    (h:actualBandColorHSsq (actualBandColorDifference U x p)≤actualBandDifferenceScale η K p):
    actualBandCappedDifference U x η K p=actualBandColorDifference U x p:=by
  unfold actualBandCappedDifference
  rw [actualBareBlockProfile_one _ ((div_le_iff₀ hs).mpr (by simpa using h))]
  simp

/-- Retain both actual read routes; the canonical branch is not an
extra independent exponent label. -/
def actualBandGroupedReadList (x:Paper.Lattice N)(p:ActualOccupiedTwoBandPaths):
    List (Paper.Lattice N×Fin 4):=
  actualOccupiedPaperReadList x (actualBandJoinedRoute p)++
    actualOccupiedPaperReadList x (actualBandComparisonRoute p)

/-- Actual grouped residual coefficient, with explicit intermediate spin.
The factor 24^-2 comes solely from the two coordinate-order averages.
AP from joined physical route already accounts for every winding. -/
def actualBandGroupedSquareCoeff (M:ℕ)(hM:0<M)(kind:ActualOccupiedColumnKind)
    (U:Paper.GaugeField N)(cut:Paper.Lattice N)(η K:ℝ)
    (x y:Paper.Component N)(p:ActualOccupiedTwoBandPaths)(s:Fin 4):ℂ:=
  if actualOccupiedPaperRouteEnd x.1 (actualBandJoinedRoute p)=y.1 then
    actualOccupiedSpinFourier M hM kind p.1.1 x.2.1 s*
      actualOccupiedSpinFourier M hM kind p.2.1 s y.2.1/(24:ℂ)^2*
      actualOccupiedPaperAP cut x.1 (actualBandJoinedRoute p)*
      actualBandCappedDifference U x.1 η K p x.2.2 y.2.2
  else 0

/-- Actual countable residual bank: no path cutoff or arbitrary identity
completion substituted for the free convolution cancellation. -/
def actualOccupiedBandError (M:ℕ)(hM:0<M)(kind:ActualOccupiedColumnKind)
    (U:Paper.GaugeField N)(cut:Paper.Lattice N)(η K:ℝ):Paper.FieldOp N:=
  fun x y=>∑'p:ActualOccupiedTwoBandPaths×Fin 4,
     actualBandGroupedSquareCoeff M hM kind U cut η K x y p.1 p.2

def actualOccupiedBandTransported (M:ℕ)(hM:0<M)(kind:ActualOccupiedColumnKind)
    (U:Paper.GaugeField N)(cut:Paper.Lattice N):Paper.FieldOp N:=
  fun x y=>∑'p:ActualOccupiedFourierPath,
     actualOccupiedBandPathCoeff M hM kind U cut x y p

/-- Exact original binomial corrected extension on the actual field.
Away from cap not asserted to be a projection. On cap the grouped
error is transported²−I by full Fourier convolution, not finite
truncation. The actual original binomial coefficient is
(-1)^k choose(2k,k)/4^k. -/
def actualBandBinomialCoefficient (k:ℕ):ℂ:=
  (-1:ℂ)^k*(Nat.choose (2*k) k:ℂ)/(4:ℂ)^k

def actualOccupiedBandExtension (M:ℕ)(hM:0<M)(kind:ActualOccupiedColumnKind)
    (U:Paper.GaugeField N)(cut:Paper.Lattice N)(η K:ℝ):Paper.FieldOp N:=
  (1/2:ℂ) • ((1:Paper.FieldOp N)+
    actualOccupiedBandTransported M hM kind U cut*
      (∑'k:ℕ,actualBandBinomialCoefficient k •
        actualOccupiedBandError M hM kind U cut η K ^ k))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualBandCappedDifference_exact
