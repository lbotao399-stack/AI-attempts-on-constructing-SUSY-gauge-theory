import ActualAnalyticLaurentLiftContour432
import OriginalActualPhysicalFlatSymbolEntry851

/-! Actual ordinary physical positive row symbols (8.29)–(8.34)
built from typed cumulative diagonal history and regular dual T,
not arbitrary H, T, C3 or square-root witnesses. Fixed stage
coefficients/contour interval values must come from actual bounds.
Literal Fourier path-entry adapters retain physical lifted labels.
No replay or native analytic gap/duality proof claimed. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix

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

/-- Centered ordinary alias reindex for momentum inversion.
On actual odd soft L, centered integer l ↦−l. Hard L=2 is a
separate translated alias bank, not this ordinary formula. -/
def actualOrdinaryNegativeAlias (step:ActualOrdinaryHistoryStep)(l:HistAlias step.L):
    HistAlias step.L:=
  fun μ=>⟨step.L-1-(l μ).val,by have h:= (l μ).isLt; omega⟩

/-- For actual odd soft L, reversed centered alias at −p is
literally −k_l, not another physical mode. -/
theorem actualOrdinaryNegativeAliasMomentum (step:ActualOrdinaryHistoryStep)
    (hodd:step.L%2=1)(p:HistMomentum)(l:HistAlias step.L):
    histAliasMomentum step.L (-p) (actualOrdinaryNegativeAlias step l)=
      -(histAliasMomentum step.L p l):=by
  funext i
  have hc: step.L-1-(l i).val+(l i).val=2*((step.L-1)/2):=by
    have hlt:=(l i).isLt
    omega
  have hc': ((step.L-1-(l i).val:ℕ):ℂ)+(l i).val=
       2*(((step.L-1)/2:ℕ):ℂ):=by exact_mod_cast hc
  have hl:(step.L:ℂ)≠0:=by exact_mod_cast step.hL.ne'
  simp only [histAliasMomentum,actualOrdinaryNegativeAlias,Pi.neg_apply]
  field_simp [hl]
  linear_combination (2*Real.pi:ℂ)*hc'

def actualRegularTAliasDual (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (p:HistMomentum)(l:HistAlias step.L):Matrix HistTwo HistTwo ℂ:=
  (actualRegularTAlias S step (-p) (actualOrdinaryNegativeAlias step l))ᵀ

/-- Actual physical mixed counting for T* Hinv T. Coarse-to-fine T
aliases carry L^4 in the fine cell norm; this factor belongs HERE,
not in the physical Fourier coefficient or the same-level rows. -/
def actualTMetricGram (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (c:ActualOrdinaryRowConstants)(p:HistMomentum):Matrix HistTwo HistTwo ℂ:=
  (step.L:ℂ)^4 • ∑l:HistAlias step.L,
    actualRegularTAliasDual S step p l*
    actualModifiedHinv S c.σfine (histAliasMomentum step.L p l)*
    actualRegularTAlias S step p l

def actualOrdinaryZstar (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (c:ActualOrdinaryRowConstants)(p:HistMomentum):Matrix HistTwo HistTwo ℂ:=
  actualModifiedHinv (actualOrdinaryPoleStep S step) c.σout p-
    actualTMetricGram S step c p-
    ((step.κ:ℂ)⁻¹) • (histD1 p*histD1star p)

def actualOrdinaryFstar (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (c:ActualOrdinaryRowConstants)(p:HistMomentum):Matrix HistTwo HistTwo ℂ:=
  let Ho:=actualModifiedH (actualOrdinaryPoleStep S step) c.σout p
  Ho*actualOrdinaryZstar S step c p*Ho

def actualOrdinaryC3 (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (c:ActualOrdinaryRowConstants)(p:HistMomentum):Matrix HistThree HistThree ℂ:=
  actualC3FromDefect (actualOrdinaryFstar S step c) c.γ3 p

def actualOrdinaryC3root (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (c:ActualOrdinaryRowConstants)(p:HistMomentum):Matrix HistThree HistThree ℂ:=
  actualPositiveContourRoot c.complementRoot.lower c.complementRoot.upper
    (actualOrdinaryC3 S step c) p

/-- Literal actual (8.33) fine mixed M_f, with actual typed J,T,H. -/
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

def actualOrdinaryNbottom (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (c:ActualOrdinaryRowConstants)(p:HistMomentum):Matrix HistThree HistDoubledTwo ℂ:=
  let O:=actualOrdinaryPoleStep S step
  actualOrdinaryC3root S step c p*histDnext 2 p*
    actualModifiedHinv O c.σout p*
    actualComplexSymbolDual (actualJSymbol O c.σout c.cdout c.outRoot) p

def actualOrdinaryN (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (c:ActualOrdinaryRowConstants)(p:HistMomentum):Matrix HistComplement HistDoubledTwo ℂ:=
  fun row col=>match row with
  | .inl a=>actualOrdinaryNtop S step c p a col
  | .inr a=>actualOrdinaryNbottom S step c p a col

/-- Exact physical mixed cell Fourier symbol, no new L^4 factor. -/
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

/-- Same-level output-only noise carry M_n and complement N read
actual copied W. Mixed fine M_f above reads Ubar. None are
recomputed on active post-z U; row-square products use the actual
truncated matrices, not the flat isometry. -/
def actualOrdinaryMnPhysicalPath {m:ℕ}[NeZero m]
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(c:ActualOrdinaryRowConstants)
    (z:LiftVector)(W:Config m)(R:ℕ)(x:Site m)(route:List Step)(a:Fin 4)(b:HistDoubledTwo)(ca cb:Fin 3):ℝ:=
  actualPrescribedGaugePathCoefficient
    (restrictActualRealMomentum (actualOrdinaryMn S step c)) z W R x route a b ca cb

def actualOrdinaryNPhysicalPath {m:ℕ}[NeZero m]
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(c:ActualOrdinaryRowConstants)
    (z:LiftVector)(W:Config m)(R:ℕ)(x:Site m)(route:List Step)(a:HistComplement)(b:HistDoubledTwo)
    (ca cb:Fin 3):ℝ:=
  actualPrescribedGaugePathCoefficient
    (restrictActualRealMomentum (actualOrdinaryN S step c)) z W R x route a b ca cb

#print axioms actualOrdinaryNegativeAliasMomentum

end Step17Source.Occupied.HardTwo
