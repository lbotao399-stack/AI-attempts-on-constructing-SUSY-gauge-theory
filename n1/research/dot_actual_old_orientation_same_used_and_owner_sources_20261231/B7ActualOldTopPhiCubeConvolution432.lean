import B7ActualOldNativeCubeTwoChord432
import B7ActualOldTopWilsonResidualRows432
import ActualHistoryExteriorD2D1432
import OriginalActualNativeSignedPathStokes948
import ActualCompoundSelectedCurvatureJet432

/-! Actual OLD top ell two-chord cube-convolution numeric
roster. The true top symbol (16.1) has scalar φ(Δ) after
d2, as proved in math note from exterior identity. This
source gives actual φ Fourier coefficient and concrete
lifted displacement/left incidence/cube tickets with true
raw transport and full read roster. It does NOT assert
that canonical ell's original route equals concatenated
route; original route-swap correction is separate. Native
analytic contour/root and coefficient equality unreplayed. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeSignedPathStokes948 XuGap.ActualPhysicalFlatSymbolEntry851
open XuGap.ActualMicroscopicRowsU01
open scoped BigOperators Matrix

/-- Rationalized actual top φ, no division by Δ=0.
The principal complex square root is the analytic positive
branch on the original admitted top strip. -/
def actualOldTopPhiScalar432 (row:ActualOrdinaryRowConstants)(p:HistMomentum):ℂ:=
  let B:=1+(row.σfine:ℂ)*histDelta p
  -(row.σfine:ℂ)/(B*(Complex.sqrt (B⁻¹-(row.cdfine:ℂ))+
    (Real.sqrt (1-row.cdfine):ℂ)))

def actualOldTopPhiSymbol432 (row:ActualOrdinaryRowConstants)(p:HistMomentum):Matrix Unit Unit ℂ:=
  fun _ _=>actualOldTopPhiScalar432 row p

def actualOldTopPhiCoeff432(row:ActualOrdinaryRowConstants)(v:LiftVector):ℝ:=
  actualPhysicalFourierCoefficient (restrictActualRealMomentum (actualOldTopPhiSymbol432 row))
    v () ()

/-- Actual complete old free correction symbol before
covariantization; d2^sharp φ(Δ) d2 (φ scalar). Its equality
to exact old top ell minus c_ell I is the exterior/positive
root identity in companion math. -/
def actualOldTopPhiCorrectionSymbol432
    (row:ActualOrdinaryRowConstants)(p:HistMomentum):Matrix HistTwo HistTwo ℂ:=
  actualOldTopPhiScalar432 row p • (histDnextStar 2 p*histDnext 2 p)

/-- Exact original sorted positive triple convention for the
literal finite HistFace 3 labels of the exterior differential. -/
def actualOldTopCubeAxes432(I:HistThree):Fin 3→Fin 4:=
  if I=actualHistFace012_432 then ![0,1,2]
  else if I=actualHistFace013_432 then ![0,1,3]
  else if I=actualHistFace023_432 then ![0,2,3]
  else ![1,2,3]

/-- One actual ordered occurrence: left exterior incidence I,μ,
left shifted/unshifted branch, true integer Laurent displacement,
and actual distinct signed eight-word cube correction key.
This is not a reduced list of nonzero numerical values. -/
structure ActualOldTopCubeConvolutionKey432 where
  I:HistThree
  μ:Fin 4
  shifted:Bool
  v:LiftVector
  word:ActualOldCubeCorrectionKey432

/-- Left symbol qμ(-p)=exp(-ipμ)−1: shifted branch takes the
actual negative stored predecessor step, then φ's lifted
canonical path; unshifted just φ path. -/
def actualOldTopCubeConvolutionRoute432(q:ActualOldTopCubeConvolutionKey432):List Step:=
  (if q.shifted then [Sum.inr q.μ] else [])++canonicalRoute q.v

def actualOldTopCubeConvolutionCoeff432(row:ActualOrdinaryRowConstants)
    (J:HistTwo)(q:ActualOldTopCubeConvolutionKey432):ℝ:=
  (actualHistD2Coeff432 q.I J q.μ:ℝ)*
    (if q.shifted then 1 else -1)*actualOldTopPhiCoeff432 row q.v

variable {n:ℕ}[NeZero n]
/-- Actual native row-to-cube transport, all colors contracted
before the absolute entry price. Literal signedTransport
uses actual inverse predecessor. No separate raw field. -/
def actualOldTopCubeConvolutionValue432
    (row:ActualOrdinaryRowConstants)(U:Config n)(x:Site n)
    (J:HistTwo)(a:Fin 3)(q:ActualOldTopCubeConvolutionKey432):ℝ:=
  let route:=actualOldTopCubeConvolutionRoute432 q
  let y:=endSigned x route
  let R:=signedTransport U x route
  let axes:=actualOldTopCubeAxes432 q.I
  actualOldTopCubeConvolutionCoeff432 row J q*
    ∑ b:Fin 3,adjColor R a b*
      actualOldCubeCorrectionTerm432 U y (axes 0) (axes 1) (axes 2) b q.word

/-- Complete actual signed route and every stored cube edge.
Keep all true potential reads, even when incidence coefficient
zero or two numerical corrections happen to coincide. Actual
same original selector/owner/guard support added separately. -/
def actualOldTopCubeConvolutionReads432(x:Site n)
    (q:ActualOldTopCubeConvolutionKey432):Finset (Link n):=
  let route:=actualOldTopCubeConvolutionRoute432 q
  let y:=endSigned x route
  let axes:=actualOldTopCubeAxes432 q.I
  (routeStoredLinks x route).toFinset ∪
    actualOldCubeCorrectionReadRoster432 y (axes 0) (axes 1) (axes 2) q.word

theorem actualOldTopRawRouteReadEq432 (U V:Config n)(x:Site n)(route:List Step)
    (h:∀e∈routeStoredLinks x route,U e=V e):
    signedTransport U x route=signedTransport V x route:=by
  induction route generalizing x with
  | nil=>rfl
  | cons s p ih=>
    have he:U (routeStoredLink x s)=V (routeStoredLink x s):=
      h _ (by simp [routeStoredLinks])
    have hstep:stepUnit U x s=stepUnit V x s:=by
      cases s with
      | inl j=>simpa [routeStoredLink,stepUnit] using he
      | inr j=>simpa [routeStoredLink,stepUnit] using congrArg Inv.inv he
    have hp:=ih (stepEnd x s)
      (fun e he=>h e (by simp [routeStoredLinks,he]))
    simp [signedTransport,hstep,hp]

/-- The explicit actual concatenated cube value depends
only on its registered true route and cube read union.
The structural source still records actual row selector
and true output/owner guards separately. -/
theorem actualOldTopCubeConvolutionReadEq432
    (row:ActualOrdinaryRowConstants)(U V:Config n)(x:Site n)
    (J:HistTwo)(a:Fin 3)(q:ActualOldTopCubeConvolutionKey432)
    (h:∀e∈actualOldTopCubeConvolutionReads432 x q,U e=V e):
    actualOldTopCubeConvolutionValue432 row U x J a q=
      actualOldTopCubeConvolutionValue432 row V x J a q:=by
  let route:=actualOldTopCubeConvolutionRoute432 q
  let y:=endSigned x route
  let axes:=actualOldTopCubeAxes432 q.I
  have ht:signedTransport U x route=signedTransport V x route:=
    actualOldTopRawRouteReadEq432 U V x route (fun e he=>h e (by
      unfold actualOldTopCubeConvolutionReads432
      exact Finset.mem_union_left _ (List.mem_toFinset.mpr he)))
  have hc(b:Fin 3):actualOldCubeCorrectionTerm432 U y (axes 0) (axes 1) (axes 2) b q.word=
      actualOldCubeCorrectionTerm432 V y (axes 0) (axes 1) (axes 2) b q.word:=
    actualOldCubeCorrection_readEq432 U V y (axes 0) (axes 1) (axes 2) b q.word
      (fun e he=>h e (by unfold actualOldTopCubeConvolutionReads432
        exact Finset.mem_union_right _ he))
  change actualOldTopCubeConvolutionCoeff432 row J q*
    (∑ b:Fin 3,adjColor (signedTransport U x route) a b*
      actualOldCubeCorrectionTerm432 U y (axes 0) (axes 1) (axes 2) b q.word)=
    actualOldTopCubeConvolutionCoeff432 row J q*
    (∑ b:Fin 3,adjColor (signedTransport V x route) a b*
      actualOldCubeCorrectionTerm432 V y (axes 0) (axes 1) (axes 2) b q.word)
  rw [ht]
  simp_rw [hc]

end Step17Source.Occupied.Marked
