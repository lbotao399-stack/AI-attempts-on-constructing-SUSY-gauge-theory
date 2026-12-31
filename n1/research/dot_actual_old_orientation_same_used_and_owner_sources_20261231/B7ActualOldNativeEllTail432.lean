import ActualOldSingleGridGaugeHistory432
import ActualPhysicalRowMatrixRegistration432
import OriginalActualPhysicalFlatSymbolEntry851
import OriginalActualNativeCurvatureChord851
import ActualOldOrdinaryRelaxedSelectorPhysicalReads432
import B7ActualOldSelectedAffineNativeChart432
import Mathlib.Tactic

/-! Actual original old long base-tail labels, completely native
physical gauge path values from the SAME canonical flat-symbol
coefficient used by registeredOrdinaryInput. Fine negative and
output positive exponent signs separate; true integer lifted
columns retained even when their periodic endpoints coincide.
Exactly at least one cutoff-excluded column in an ordered pair.
No hard2 or new coefficient law. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualPhysicalRowsBuild851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeSignedPathStokes948
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]

abbrev ActualOldNativeEllColumn432:=LiftVector×HistTwo

def actualOldNativeEllColumnPath432(q:ActualOldNativeEllColumn432):List Step:=canonicalRoute q.1
def actualOldNativeEllColumnTarget432(p:RegisteredFace n)(q:ActualOldNativeEllColumn432):RegisteredFace n:=
  (endSigned p.1 (actualOldNativeEllColumnPath432 q),q.2)

def actualOldNativeEllColumnValue432
    (F:FlatSymbol HistTwo HistTwo)(U:Config n)(p:RegisteredFace n)
    (q:ActualOldNativeEllColumn432)(a:Fin 3):ℝ:=
  let b:=actualOldNativeEllColumnTarget432 p q
  actualPhysicalFourierCoefficient F q.1 p.2 q.2*
    (∑c:Fin 3,gaugeTransportEntry U p.1 (actualOldNativeEllColumnPath432 q) a c*
      faceK U b.1 (orderedFaceAxis b.2 0) (orderedFaceAxis b.2 1) c)

def actualOldNativeEllKeep432(U:Config n)(t rsel:ℝ)(p:RegisteredFace n):Bool:=
  retained t rsel registeredFaceDistance
    (fun q=>chord (plaquetteGroup U q.1 (orderedFaceAxis q.2 0) (orderedFaceAxis q.2 1))) p

def actualOldNativeEllPair432
    (F:FlatSymbol HistTwo HistTwo)(U:Config n)(t rsel:ℝ)(p:RegisteredFace n)
    (q₁ q₂:ActualOldNativeEllColumn432):ℝ:=
  if actualOldNativeEllKeep432 U t rsel p then
    (∑a:Fin 3,actualOldNativeEllColumnValue432 F U p q₁ a*
      actualOldNativeEllColumnValue432 F U p q₂ a)/2 else 0

/-- The literal tail predicate is on true integer lift path
lengths before periodic summation. Both excluded contributes
ONCE, not once per omitted column. -/
def actualOldNativeEllTail432(cut:ℕ)(q₁ q₂:ActualOldNativeEllColumn432):Prop:=
  cut<(actualOldNativeEllColumnPath432 q₁).length∨
    cut<(actualOldNativeEllColumnPath432 q₂).length

def actualOldNativeEllTailValue432
    (F:FlatSymbol HistTwo HistTwo)(U:Config n)(t rsel:ℝ)(cut:ℕ)(p:RegisteredFace n)
    (q₁ q₂:ActualOldNativeEllColumn432):ℝ:=by
  classical
  exact if actualOldNativeEllTail432 cut q₁ q₂ then
    actualOldNativeEllPair432 F U t rsel p q₁ q₂ else 0

/-- Finite exact physical cutoff column, derived by the same
boundedLiftVector encoder and physical route length test
as actualCanonicalGaugeCoefficient. No fabricated shortest path. -/
def actualOldNativeEllCutColumn432
    (F:FlatSymbol HistTwo HistTwo)(U:Config n)(cut:ℕ)(p:RegisteredFace n)(a:Fin 3):ℝ:=
  ∑z:Fin 4→Fin (2*cut+1),∑b:HistTwo,
    if (canonicalRoute (boundedLiftVector cut z)).length≤cut then
      actualOldNativeEllColumnValue432 F U p (boundedLiftVector cut z,b) a else 0

/-- Exact same native finite row coefficient times physical
curvature, by expanding actual canonical symbol coefficient
and selecting the true endpoint (including winding). -/
theorem actualOldNativeEllCutColumnExact432
    (F:FlatSymbol HistTwo HistTwo)(U:Config n)(cut:ℕ)(p:RegisteredFace n)(a:Fin 3):
    actualOldNativeEllCutColumn432 F U cut p a=
      ∑q:RegisteredFace n,∑c:Fin 3,
        actualCanonicalGaugeCoefficient F U cut p.1 q.1 p.2 q.2 a c*
        faceK U q.1 (orderedFaceAxis q.2 0) (orderedFaceAxis q.2 1) c:=by
  classical
  unfold actualOldNativeEllCutColumn432
  -- finite sums commute; actual q=(y,b); endSigned picks unique y
  simp only [actualCanonicalGaugeCoefficient,Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  -- expose the two finite sums and the unique native endpoint
  simp_rw [Finset.sum_comm (s:=Finset.univ)]
  simp [actualOldNativeEllColumnValue432,actualOldNativeEllColumnTarget432,
    actualOldNativeEllColumnPath432,Finset.mul_sum,Finset.sum_ite_eq']

/-- Grouped finite pair identity is exact before every absolute
bound, and is the literal finite component of the full row
square. Full-minus-cut then follows from absolute convergence
of the already established true old Fourier coefficient rows. -/
def actualOldNativeEllCutSquare432
    (F:FlatSymbol HistTwo HistTwo)(U:Config n)(t rsel:ℝ)(cut:ℕ)(p:RegisteredFace n):ℝ:=
  if actualOldNativeEllKeep432 U t rsel p then
    (∑a:Fin 3,(actualOldNativeEllCutColumn432 F U cut p a)^2)/2 else 0

def actualOldNativeEllFaceRead432(p:RegisteredFace n):Finset (Link n):=
  {(p.1,orderedFaceAxis p.2 0),
    (advance p.1 (orderedFaceAxis p.2 0),orderedFaceAxis p.2 1),
    (advance p.1 (orderedFaceAxis p.2 1),orderedFaceAxis p.2 0),
    (p.1,orderedFaceAxis p.2 1)}

/-- Exact complete possible native raw stored-link roster:
all actual relaxed selector candidates, both true integer
routes and endpoint plaquettes. This is before signed-channel
read map back to original physical input, and retains all
negative tests regardless of numerical coefficient. -/
def actualOldNativeEllPairRead432
    (t rsel:ℝ)(p:RegisteredFace n)(q₁ q₂:ActualOldNativeEllColumn432):Finset (Link n):=
  ((actualOldRelevantSelectorFaces432 t rsel registeredFaceDistance p).biUnion
    actualOldNativeEllFaceRead432)∪
  (actualRouteReads p.1 (actualOldNativeEllColumnPath432 q₁)).toFinset∪
    actualOldNativeEllFaceRead432 (actualOldNativeEllColumnTarget432 p q₁)∪
  (actualRouteReads p.1 (actualOldNativeEllColumnPath432 q₂)).toFinset∪
    actualOldNativeEllFaceRead432 (actualOldNativeEllColumnTarget432 p q₂)

end Step17Source.Occupied.Marked
