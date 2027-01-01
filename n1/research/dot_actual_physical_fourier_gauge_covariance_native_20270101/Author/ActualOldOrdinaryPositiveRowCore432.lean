import ActualOrdinaryRegularDualColumnSymbol432
import OriginalActualSixPhysicalRows851
import OriginalActualPhysicalGaugeCoefficientCore851
import ActualOldRegisteredMixedEndpointCore432
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Exact literal actual ordinary mixed/noise/ell numerical symbols
from corrected actual history dual T and the original contour root
DEFINITION. No C3 complement positivity or analytic uniformity
claimed by this split. Import this core rather than duplicate the
declarations from the original compound positive row files. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualSixPhysicalRows851
open scoped BigOperators Matrix Interval
def actualPositiveContourRoot {I:Type}[Fintype I][DecidableEq I]
    (m M:ℝ)(B:HistMomentum→Matrix I I ℂ)(p:HistMomentum):Matrix I I ℂ:=
  fun a b=>∫ t in (0:ℝ)..1,
    let phase:=Complex.exp ((2*Real.pi:ℂ)*Complex.I*(t:ℂ))
    let z:=(((m+M)/2:ℝ):ℂ)+((M/2:ℝ):ℂ)*phase
    Complex.exp (Complex.log z/2)*(((z • (1:Matrix I I ℂ)-B p)⁻¹) a b)*((M/2:ℝ):ℂ)*phase


abbrev HistTwo:=HistFace 2
abbrev HistThree:=HistFace 3
abbrev HistDoubledTwo:=HistTwo⊕HistTwo
abbrev HistComplement:=HistDoubledTwo⊕HistThree

structure ActualRootBounds where
  lower:ℝ
  upper:ℝ

structure ActualOrdinaryRowConstants where
  σfine:ℝ
  σout:ℝ
  cdfine:ℝ
  cdout:ℝ
  γ3:ℝ
  fineRoot:ActualRootBounds
  outRoot:ActualRootBounds
  complementRoot:ActualRootBounds

/-- Original (8.29) actual modified inverse from the actual diagonal
history H and true exterior differential. -/
def actualModifiedHinv (S:ActualDiagonalPoleSplit)(σ:ℝ)(p:HistMomentum):
    Matrix HistTwo HistTwo ℂ:=
  let Hi:=(actualRegularHsymbol S p)⁻¹
  Hi+(σ:ℂ) • (Hi*histDnextStar 2 p*histDnext 2 p*Hi)

def actualModifiedH (S:ActualDiagonalPoleSplit)(σ:ℝ)(p:HistMomentum):Matrix HistTwo HistTwo ℂ:=
  (actualModifiedHinv S σ p)⁻¹

def actualEllSymbol (S:ActualDiagonalPoleSplit)(σ cd:ℝ)(B:ActualRootBounds)
    (p:HistMomentum):Matrix HistTwo HistTwo ℂ:=
  actualPositiveContourRoot B.lower B.upper
    (fun p'=>actualModifiedH S σ p'-(cd:ℂ) • (1:Matrix HistTwo HistTwo ℂ)) p

def actualJSymbol (S:ActualDiagonalPoleSplit)(σ cd:ℝ)(B:ActualRootBounds)
    (p:HistMomentum):Matrix HistDoubledTwo HistTwo ℂ:=
  fun row col=>match row with
  | .inl a=>if a=col then (Real.sqrt cd:ℂ) else 0
  | .inr a=>actualEllSymbol S σ cd B p a col

/-- Actual analytic adjoint on ordinary-real periodic symbols,
evaluated at −p and transposed, no complex Hermitian operation at
nonreal momentum. -/
def actualComplexSymbolDual {I J:Type}(A:HistMomentum→Matrix I J ℂ)
    (p:HistMomentum):Matrix J I ℂ:=(A (-p))ᵀ

def actualOrdinaryMf (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (c:ActualOrdinaryRowConstants)(p:HistMomentum)(l:HistAlias step.L):
    Matrix HistDoubledTwo HistDoubledTwo ℂ:=
  let k:=histAliasMomentum step.L p l
  let O:=actualOrdinaryPoleStep S step
  actualJSymbol S c.σfine c.cdfine c.fineRoot k*
    actualModifiedHinv S c.σfine k*actualRegularTAlias S step p l*
    actualComplexSymbolDual (actualJSymbol O c.σout c.cdout c.outRoot) p

def actualOrdinaryMn (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (c:ActualOrdinaryRowConstants)(p:HistMomentum):Matrix (Fin 4) HistDoubledTwo ℂ:=
  let O:=actualOrdinaryPoleStep S step
  (((Real.sqrt step.κ)⁻¹:ℝ):ℂ) •
    (histD1star p*actualComplexSymbolDual (actualJSymbol O c.σout c.cdout c.outRoot) p)

def actualOrdinaryPj (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (c:ActualOrdinaryRowConstants)(p:HistMomentum):Matrix HistDoubledTwo HistDoubledTwo ℂ:=
  let O:=actualOrdinaryPoleStep S step
  actualJSymbol O c.σout c.cdout c.outRoot p*
    actualModifiedHinv O c.σout p*
    actualComplexSymbolDual (actualJSymbol O c.σout c.cdout c.outRoot) p

def actualOrdinaryNtop (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (c:ActualOrdinaryRowConstants)(p:HistMomentum):Matrix HistDoubledTwo HistDoubledTwo ℂ:=
  1-actualOrdinaryPj S step c p

def actualOrdinaryMfCell (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (c:ActualOrdinaryRowConstants)(r:LiftVector)(p:HistMomentum):
    Matrix HistDoubledTwo HistDoubledTwo ℂ:=
  ∑l:HistAlias step.L,
    Complex.exp (Complex.I*(∑i,histAliasMomentum step.L p l i*(r i:ℂ))) •
      actualOrdinaryMf S step c p l

def restrictActualRealMomentum {I J:Type}(A:HistMomentum→Matrix I J ℂ):
    FlatSymbol I J:=fun p=>A (fun i=>(p i:ℂ))

/-- One actual mixed M_f lifted cell displacement, through its true
prescribed physical path at the copied fine field Ubar. No arbitrary
new scalar coefficient. R is actual lifted route cutoff. -/
def actualOrdinaryMfPhysicalPath {n:ℕ}[NeZero n]
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(c:ActualOrdinaryRowConstants)
    (r z:LiftVector)(Ubar:Config n)(R:ℕ)(x:Site n)
    (route:List Step)(a b:HistDoubledTwo)(ca cb:Fin 3):ℝ:=
  actualPrescribedGaugePathCoefficient
    (restrictActualRealMomentum (actualOrdinaryMfCell S step c r)) z Ubar R x route a b ca cb


/-- Fine ell on actual field U, and the same flat coefficient/path
at copied Ubar for the affine derivative. Both slots remain
distinct; the source caller must use raw U only for raw ell. -/
def actualOrdinaryFineEllPath {n:ℕ}[NeZero n]
    (S:ActualDiagonalPoleSplit)(c:ActualOrdinaryRowConstants)(z:LiftVector)
    (U:Config n)(R:ℕ)(x:Site n)(route:List Step)(a b:HistTwo)(ca cb:Fin 3):ℝ:=
  actualPrescribedGaugePathCoefficient
    (restrictActualRealMomentum (actualEllSymbol S c.σfine c.cdfine c.fineRoot)) z U R x route a b ca cb

def actualOrdinaryFineEllRawCopyPair {n:ℕ}[NeZero n]
    (S:ActualDiagonalPoleSplit)(c:ActualOrdinaryRowConstants)(z:LiftVector)
    (U Ubar:Config n)(R:ℕ)(x:Site n)(route:List Step)(a b:HistTwo)(ca cb:Fin 3):ℝ×ℝ:=
  (actualOrdinaryFineEllPath S c z U R x route a b ca cb,
   actualOrdinaryFineEllPath S c z Ubar R x route a b ca cb)

/-- Coarse curvature ell' reads the same true W for both raw and
copied row records. -/
def actualOrdinaryOutEllPath {m:ℕ}[NeZero m]
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(c:ActualOrdinaryRowConstants)
    (z:LiftVector)(W:Config m)(R:ℕ)(x:Site m)(route:List Step)(a b:HistTwo)(ca cb:Fin 3):ℝ:=
  actualPrescribedGaugePathCoefficient
    (restrictActualRealMomentum (actualEllSymbol (actualOrdinaryPoleStep S step) c.σout c.cdout c.outRoot))
    z W R x route a b ca cb

abbrev RegisteredFace (n:ℕ):=Site n × HistTwo
abbrev RegisteredBond (m:ℕ):=Link m
abbrev RegisteredComplement (m:ℕ):=Site m × HistComplement × Fin 3

def orderedFaceAxis (I:HistTwo)(j:Fin 2):Fin 4:=
  if j=0 then I.val.min' (by
    have h:=I.property
    exact Finset.card_pos.mp (by omega))
  else I.val.max' (by
    have h:=I.property
    exact Finset.card_pos.mp (by omega))
def registeredDoubledFace (I:HistTwo)(j:Fin 2):HistDoubledTwo:=
  if j=0 then .inl I else .inr I
variable {n m:ℕ}[NeZero n][NeZero m]
def registeredOrdinaryMf (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(c:ActualOrdinaryRowConstants)
    (Ubar:Config n)(R:ℕ)(x:Site n)(y:Site m)
    (a b:HistDoubledTwo)(ca cb:Fin 3):ℝ:=by
  classical
  exact ∑ u:Fin 4→Fin (2*R+1),
    let z:=boundedLiftVector R u
    let r:=actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)
    if registeredCellHit (nativeCenteredParent step.L x) z y then
      actualOrdinaryMfPhysicalPath S step c r z Ubar R x
        (canonicalRoute (registeredMixedDisplacement step.L r z)) a b ca cb else 0

/-- Native output same-level blocks use the same physical W and physical
length cutoff transported to output units, not a flat norm replacement. -/
def registeredOutEll (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (c:ActualOrdinaryRowConstants)(W:Config m)(Rout:ℕ):
    Matrix (RegisteredFace m×Fin 3) (RegisteredFace m×Fin 3) ℝ:=
  fun a b=>actualCanonicalGaugeCoefficient
    (restrictActualRealMomentum (actualEllSymbol (actualOrdinaryPoleStep S step)
      c.σout c.cdout c.outRoot)) W Rout a.1.1 b.1.1 a.1.2 b.1.2 a.2 b.2

def registeredMn (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (c:ActualOrdinaryRowConstants)(W:Config m)(Rout:ℕ)
    (a:BC (RegisteredBond m))(b:CC (RegisteredFace m)):ℝ:=
  actualCanonicalGaugeCoefficient (restrictActualRealMomentum (actualOrdinaryMn S step c))
    W Rout a.1.1 b.1.1 a.1.2 (registeredDoubledFace b.1.2 b.2.1) a.2 b.2.2


end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryMf
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryMn
#print axioms Step17Source.Occupied.HardTwo.registeredOrdinaryMf
