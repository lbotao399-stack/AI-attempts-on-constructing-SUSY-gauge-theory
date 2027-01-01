import ActualOldOrdinaryPositiveRowCore432
import ActualOrdinaryNegativeAliasCore432
import OriginalActualSixPhysicalRows851
import OriginalActualPhysicalGaugeCoefficientCore851
import ActualOldRegisteredMixedEndpointCore432
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Actual literal complement definitions only, same corrected T. No claim C3 positivity. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open MeasureTheory
open XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualSixPhysicalRows851
open scoped BigOperators Matrix
def histMomentumPartial (f:HistMomentum→ℂ)(i:Fin 4)(p:HistMomentum):ℂ:=
  deriv (fun z:ℂ=>f (Function.update p i z)) (p i)

def histMomentumLine (p:HistMomentum)(i:Fin 4)(t:ℝ):HistMomentum:=
  Function.update p i ((t:ℂ)*p i)

/-- For ε=±1, integral formula of the removable quotient by
exp(ε i p_i)-1 on the actual principal strip, incl p_i=0. -/
def histAnalyticDiv (ε:ℤ)(i:Fin 4)(f:HistMomentum→ℂ)(p:HistMomentum):ℂ:=
  (∫ t in (0:ℝ)..1,histMomentumPartial f i (histMomentumLine p i t))/
    ((ε:ℂ)*Complex.I*(∫ t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p i)))

abbrev HistExteriorSymbol:=HistMomentum→Finset (Fin 4)→ℂ
abbrev HistTensorSymbol:=HistMomentum→Finset (Fin 4)→Finset (Fin 4)→ℂ

def histExteriorContract (ε:ℤ)(d:ℕ)(u:HistExteriorSymbol):HistExteriorSymbol:=
  fun p J=>∑a:Fin 4,if a.val<d ∧ a∉J then
    (-1:ℂ)^((J.filter (fun b=>b<a)).card)*
      (Complex.exp ((ε:ℂ)*Complex.I*p a)-1)*u p (insert a J) else 0

/-- Actual descending finite-axis Koszul lift, with a removable
coordinate division and fixed signs. Only degrees of the actual
closed exterior source are nonzero. d=4 in physical application. -/
def histExteriorLift (ε:ℤ):ℕ→HistExteriorSymbol→HistExteriorSymbol
  | 0,_=>fun _ _=>0
  | d+1,u=>if hd:d<4 then
      let a:Fin 4:=⟨d,hd⟩
      let u0:HistExteriorSymbol:=fun p J=>u (Function.update p a 0) J
      let v0:=histExteriorLift ε d u0
      fun p I=>if a∈I then
        let J:=I.erase a
        (-1:ℂ)^J.card*histAnalyticDiv ε a
          (fun p'=>u p' J-histExteriorContract ε d v0 p' J) p
        else v0 p I
    else fun _ _=>0

def histContractTarget (ε:ℤ)(u:HistTensorSymbol):HistTensorSymbol:=
  fun p I J=>histExteriorContract ε 4 (fun p' I'=>u p' I' J) p I

def histContractSource (ε:ℤ)(u:HistTensorSymbol):HistTensorSymbol:=
  fun p I J=>histExteriorContract ε 4 (fun p' J'=>u p' I J') p J

def histLiftTarget (ε:ℤ)(u:HistTensorSymbol):HistTensorSymbol:=
  fun p I J=>histExteriorLift ε 4 (fun p' I'=>u p' I' J) p I

def histLiftSource (ε:ℤ)(u:HistTensorSymbol):HistTensorSymbol:=
  fun p I J=>histExteriorLift ε 4 (fun p' J'=>u p' I J') p J

def histEmbedTwoFormMatrix (F:HistMomentum→Matrix (HistFace 2) (HistFace 2) ℂ):HistTensorSymbol:=
  fun p I J=>if hi:I.card=2 then if hj:J.card=2 then F p ⟨I,hi⟩ ⟨J,hj⟩ else 0 else 0

/-- Actual double-lift recipe of original Lemma8.5: first target
q*, then source q; correct the first lift via top-degree target
cycle. This directly defines the coefficient B on actual three
forms, not an arbitrary separate rank or C3 source. -/
def histDoubleBianchiLift (F:HistMomentum→Matrix (HistFace 2) (HistFace 2) ℂ):
    HistMomentum→Matrix (HistFace 3) (HistFace 3) ℂ:=
  let R:=histEmbedTwoFormMatrix F
  let U:=histLiftTarget (-1) R
  let V:=histLiftTarget (-1) (histContractSource 1 U)
  let X:=histLiftSource 1 V
  let U':HistTensorSymbol:=fun p I J=>U p I J-histContractTarget (-1) X p I J
  let B:=histLiftSource 1 U'
  fun p I J=>B p I.val J.val

def histOrdinaryRealSym {I:Type}(B:HistMomentum→Matrix I I ℂ)
    (p:HistMomentum):Matrix I I ℂ:=
  (1/2:ℂ) • (B p+(B (fun i=>-star (p i))).map star)

def histHermitianSym {I:Type}(B:HistMomentum→Matrix I I ℂ)
    (p:HistMomentum):Matrix I I ℂ:=
  (1/2:ℂ) • (B p+(B (-p))ᵀ)

abbrev HistSignedCoord:=Equiv.Perm (Fin 4)×(Fin 4→Bool)

def histAxisSign (σ:HistSignedCoord)(i:Fin 4):ℂ:=if σ.2 i then -1 else 1

def histSignedMomentum (σ:HistSignedCoord)(p:HistMomentum):HistMomentum:=
  fun j=>histAxisSign σ (σ.1.symm j)*p (σ.1.symm j)

/-- Actual oriented cochain sign and negative-axis basepoint phase
from primary §8.2, for sorted subset I. -/
def histFaceSignedPhase (σ:HistSignedCoord)(p:HistMomentum)(I:Finset (Fin 4)):ℂ:=
  (-1:ℂ)^(∑i∈I,∑j∈I,if i<j ∧ σ.1 j<σ.1 i then (1:ℕ) else 0)*
    (∏i∈I,histAxisSign σ i)*
    Complex.exp (-Complex.I*(∑i∈I,if σ.2 i then p i else 0))

def histCohomologicalAction (r:ℕ)(σ:HistSignedCoord)(p:HistMomentum):
    Matrix (HistFace r) (HistFace r) ℂ:=
  fun J I=>if J.val=I.val.image σ.1 then histFaceSignedPhase σ p I.val else 0

def histSignedSymmetricAverage (r:ℕ)(B:HistMomentum→Matrix (HistFace r) (HistFace r) ℂ)
    (p:HistMomentum):Matrix (HistFace r) (HistFace r) ℂ:=
  (1/384:ℂ) • ∑σ:HistSignedCoord,
    (histCohomologicalAction r σ p)⁻¹*B (histSignedMomentum σ p)*
      histCohomologicalAction r σ p

/-- Actual C3 from the actual doubly closed F*, symmetry projections,
and fixed positive complement γ3 d3* d3. γ3 is selected from the
actual stage's strict range lower and finite upper bounds. -/
def actualC3FromDefect (F:HistMomentum→Matrix (HistFace 2) (HistFace 2) ℂ)
    (γ3:ℝ)(p:HistMomentum):Matrix (HistFace 3) (HistFace 3) ℂ:=
  histSignedSymmetricAverage 3 (histHermitianSym (histOrdinaryRealSym (histDoubleBianchiLift F))) p+
    (γ3:ℂ) • (histDnextStar 3 p*histDnext 3 p)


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


def actualOrdinaryNPhysicalPath {m:ℕ}[NeZero m]
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(c:ActualOrdinaryRowConstants)
    (z:LiftVector)(W:Config m)(R:ℕ)(x:Site m)(route:List Step)(a:HistComplement)(b:HistDoubledTwo)
    (ca cb:Fin 3):ℝ:=
  actualPrescribedGaugePathCoefficient
    (restrictActualRealMomentum (actualOrdinaryN S step c)) z W R x route a b ca cb

#print axioms actualOrdinaryNegativeAliasMomentum


variable {m:ℕ} [NeZero m]
def registeredN (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (c:ActualOrdinaryRowConstants)(W:Config m)(Rout:ℕ)
    (a:RegisteredComplement m)(b:CC (RegisteredFace m)):ℝ:=
  actualCanonicalGaugeCoefficient (restrictActualRealMomentum (actualOrdinaryN S step c))
    W Rout a.1 b.1.1 a.2.1 (registeredDoubledFace b.1.2 b.2.1) a.2.2 b.2.2


end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.registeredN
