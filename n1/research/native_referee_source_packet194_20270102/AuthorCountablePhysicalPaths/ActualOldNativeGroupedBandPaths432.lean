import ActualOldNativeRegularBandSymbol432
import ActualOldNativeSmoothColumnPaths432
import ActualOldNativeBareCutProjectionPaths432

/-! Exact original band grouped extension on native single-grid
links. Color product/difference is formed as the whole adjoint
3x3 matrix BEFORE the radial cap and coefficient resolution. Both
actual joined and canonical comparison reads are retained. The
generic Fourier input reuses actual first regular symbol or actual
history symbol, not an independently fitted projection. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeSignedPathStokes948
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeGroupedPathPrice851
open scoped BigOperators Matrix
open Matrix
noncomputable section
variable {n:ℕ}[NeZero n]{Read:Type}
abbrev ActualOldNativeBandPath432:=LiftVector×Equiv.Perm (Fin 4)
abbrev ActualOldNativeTwoBandPaths432:=ActualOldNativeBandPath432×ActualOldNativeBandPath432

def actualOldNativeBandRoute432(p:ActualOldNativeBandPath432):List Step:=
  actualOrderedLiftRoute p.2 p.1

def actualOldNativeBandJoinedRoute432(p:ActualOldNativeTwoBandPaths432):List Step:=
  actualOldNativeBandRoute432 p.1++actualOldNativeBandRoute432 p.2

def actualOldNativeBandTotalLift432(p:ActualOldNativeTwoBandPaths432):LiftVector:=
  fun i=>p.1.1 i+p.2.1 i

def actualOldNativeBandComparisonRoute432(p:ActualOldNativeTwoBandPaths432):List Step:=
  canonicalRoute (actualOldNativeBandTotalLift432 p)

def actualOldNativeAdjointBlock432(U:SU2):ActualColorBlock:=
  fun i j=>(adjColor U i j:ℂ)

def actualOldNativeBandColorDifference432(U:Config n)(x:Site n)(p:ActualOldNativeTwoBandPaths432):ActualColorBlock:=
  actualOldNativeAdjointBlock432 (signedTransport U x (actualOldNativeBandJoinedRoute432 p))-
    actualOldNativeAdjointBlock432 (signedTransport U x (actualOldNativeBandComparisonRoute432 p))

def actualOldNativeBandColorHSsq432(A:ActualColorBlock):ℝ:=∑a,∑b,‖A a b‖^2

def actualOldNativeBandDifferenceScale432(η K:ℝ)(p:ActualOldNativeTwoBandPaths432):ℝ:=
  (K*η*(1+(actualOldNativeBandJoinedRoute432 p).length)^2)^2

def actualOldNativeBandCappedDifference432(U:Config n)(x:Site n)(η K:ℝ)(p:ActualOldNativeTwoBandPaths432):ActualColorBlock:=
  let A:=actualOldNativeBandColorDifference432 U x p
  (actualOldNativeBareBlockProfile432 (actualOldNativeBandColorHSsq432 A/actualOldNativeBandDifferenceScale432 η K p):ℂ) • A

theorem actualOldNativeBandCappedDifferenceExact432(U:Config n)(x:Site n)(η K:ℝ)(p:ActualOldNativeTwoBandPaths432)
    (hP:0<actualOldNativeBandDifferenceScale432 η K p)
    (h:actualOldNativeBandColorHSsq432 (actualOldNativeBandColorDifference432 U x p)≤actualOldNativeBandDifferenceScale432 η K p):
    actualOldNativeBandCappedDifference432 U x η K p=actualOldNativeBandColorDifference432 U x p:=by
  unfold actualOldNativeBandCappedDifference432 actualOldNativeBareBlockProfile432
  dsimp only
  have hh:actualOldNativeBandColorHSsq432 (actualOldNativeBandColorDifference432 U x p)/
      actualOldNativeBandDifferenceScale432 η K p≤1:=(div_le_iff₀ hP).mpr (by simpa using h)
  rw [Real.smoothTransition.one_of_one_le (by linarith),Complex.ofReal_one,one_smul]

def actualOldNativeBandTransport432(F:LiftVector→Fin 4→Fin 4→ℂ)(U:Config n)(cut:NativeSite n)
    (readMap:Link n→List Read)(stride:ℕ)(a:ℝ):
    ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read where
  Path _ _:=ActualOldNativeBandPath432
  coeff x y p:=
    let route:=actualOldNativeBandRoute432 p
    if endSigned x.1 route=y.1 then
      (F p.1 x.2 y.2/24*actualOldNativeCutReadPhase432 cut (actualRouteReads x.1 route)) •
        actualOldNativeAdjointBlock432 (signedTransport U x.1 route)
    else 0
  lift _ _ p:=fun μ=>(stride:ℤ)*p.1 μ
  reads x _ p:=(actualRouteReads x.1 (actualOldNativeBandRoute432 p)).flatMap readMap
  weight _ _ p:=Real.exp (a*stride*(actualOldNativeBandRoute432 p).length)
  weight_nonneg _ _ _:=(Real.exp_pos _).le

def actualOldNativeBandError432(F:LiftVector→Fin 4→Fin 4→ℂ)(U:Config n)(cut:NativeSite n)(η K:ℝ)
    (readMap:Link n→List Read)(stride:ℕ)(a:ℝ):
    ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read where
  Path _ _:=ActualOldNativeTwoBandPaths432×Fin 4
  coeff x y p:=
    let route:=actualOldNativeBandJoinedRoute432 p.1
    if endSigned x.1 route=y.1 then
      (F p.1.1.1 x.2 p.2*F p.1.2.1 p.2 y.2/(24:ℂ)^2*
        actualOldNativeCutReadPhase432 cut (actualRouteReads x.1 route)) •
        actualOldNativeBandCappedDifference432 U x.1 η K p.1
    else 0
  lift _ _ p:=fun μ=>(stride:ℤ)*actualOldNativeBandTotalLift432 p.1 μ
  reads x _ p:=(actualRouteReads x.1 (actualOldNativeBandJoinedRoute432 p.1)++
      actualRouteReads x.1 (actualOldNativeBandComparisonRoute432 p.1)).flatMap readMap
  weight _ _ p:=Real.exp (a*stride*((actualOldNativeBandJoinedRoute432 p.1).length+
      (actualOldNativeBandComparisonRoute432 p.1).length))
  weight_nonneg _ _ _:=(Real.exp_pos _).le

def actualOldNativeBandBinomialCoefficient432 (k:ℕ):ℂ:=
  (-1:ℂ)^k*(Nat.choose (2*k) k:ℂ)/(4:ℂ)^k

def actualOldNativeBandProjection432(F:LiftVector→Fin 4→Fin 4→ℂ)(U:Config n)(cut:NativeSite n)(η K:ℝ)
    (readMap:Link n→List Read)(stride:ℕ)(a:ℝ):
    ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read:=
  let A:=actualOldNativeBandTransport432 F U cut readMap stride a
  let E:=actualOldNativeBandError432 F U cut η K readMap stride a
  ActualCountableColorPath.scale (1/2:ℂ) (ActualCountableColorPath.add ActualCountableColorPath.one
    (ActualCountableColorPath.mul A
      (ActualCountableColorPath.series actualOldNativeBandBinomialCoefficient432 (ActualCountableColorPath.pow E))))

def actualOldNativeFirstSmoothBandProjection432(L:ℕ)(hL:0<L)(U:Config n)(cut:NativeSite n)(η K:ℝ)
    (readMap:Link n→List Read)(a:ℝ):
    ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read:=
  actualOldNativeBandProjection432 (actualOldNativeOccupiedSpinFourier432 L hL .smooth) U cut η K readMap L a

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandCappedDifferenceExact432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstSmoothBandProjection432
