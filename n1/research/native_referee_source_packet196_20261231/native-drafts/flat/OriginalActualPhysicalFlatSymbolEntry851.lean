import OriginalActualNativeCanonicalLiftPath851
import OriginalActualNativeGroupedPathPrice851
import OriginalActualFlatMismatchSource851
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Actual physical ordinary flat row symbol (8.33), true alias
counting (8.2), Fourier coefficient and literal PERIODIC gauge
transport. Inputs Htilde^-1, J, T, ell and C3-root stand for the
ACTUAL cumulative metric/dual analytic source, not arbitrary
physical rows. No AP seam (these are gauge cochains). The finite
truncation retains lifted labels, not shortest torus displacement.
Source-only producer registration; no analytic/Lean replay claim. -/
namespace XuGap.ActualPhysicalFlatSymbolEntry851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
 ActualNativeSignedRootedPredictor851 ActualNativeSignedPathStokes948
 ActualNativeCanonicalLiftPath851 ActualNativeGroupedPathPrice851 ActualNativePathEdit948
 MeasureTheory
open scoped Matrix BigOperators
noncomputable section

abbrev Momentum:=Fin 4→ℝ
abbrev CellAlias (L:ℕ):=Fin 4→Fin L
abbrev FlatSymbol (I J:Type):=Momentum→Matrix I J ℂ

def physicalAliasMomentum (L:ℕ)(p:Momentum)(l:CellAlias L):Momentum:=
  fun μ=>(p μ+2*Real.pi*(((l μ).val:ℤ)-(((L-1)/2:ℕ):ℤ)))/L

/- The subtraction in the alias offset is INTEGER, not saturated
   natural subtraction; denominator positive actual odd L. The
   hard2 alias bank is equivalent after the translated root phase. -/
def physicalHardAliasMomentum (p:Momentum)(l:CellAlias 2):Momentum:=
  fun μ=>(p μ+2*Real.pi*(l μ).val)/2

def analyticRealDual {I J:Type}(F:FlatSymbol I J)(p:Momentum):Matrix J I ℂ:=
  (F (fun μ=>-p μ))ᵀ

def dotLift (p:Momentum)(z:LiftVector):ℝ:=∑ μ,p μ*(z μ:ℝ)

def physicalCellPhase (k:Momentum)(r:LiftVector):ℂ:=
  Complex.exp (Complex.I*(dotLift k r:ℂ))

def actualOrdinaryCellSymbol {I J:Type}(L:ℕ)
    (P:CellAlias L→FlatSymbol I J)(r:LiftVector):FlatSymbol I J:=
  fun p=>∑l,physicalCellPhase (physicalAliasMomentum L p l) r • P l p

def actualHardCellSymbol {I J:Type}(P:CellAlias 2→FlatSymbol I J)
    (ε:LiftVector):FlatSymbol I J:=
  fun p=>∑l,physicalCellPhase (physicalHardAliasMomentum p l) ε • P l p

variable {I J F C Q T3:Type}[Fintype I][Fintype J][Fintype F][Fintype C]
 [Fintype Q][Fintype T3][DecidableEq C]

/-- Actual alias block of original mixed M_f: fine J,Htilde^-1
at that fine momentum, T_l at external momentum, coarse J'^*.
No new L^4 on the Fourier coefficient. -/
def actualMfAlias (L:ℕ)(Jf:FlatSymbol F I)(Hinv:FlatSymbol I I)
    (T:CellAlias L→FlatSymbol I J)(Jc:FlatSymbol C J)
    (l:CellAlias L):FlatSymbol F C:=
  fun p=>Jf (physicalAliasMomentum L p l)*Hinv (physicalAliasMomentum L p l)*
    T l p*analyticRealDual Jc p

def actualMnSymbol (κ:ℝ)(dc:FlatSymbol J Q)(Jc:FlatSymbol C J):FlatSymbol Q C:=
  fun p=>((Real.sqrt κ)⁻¹:ℝ) • (analyticRealDual dc p*analyticRealDual Jc p)

def actualPjSymbol (Jc:FlatSymbol C J)(Hcinv:FlatSymbol J J):FlatSymbol C C:=
  fun p=>Jc p*Hcinv p*analyticRealDual Jc p

def actualNtopSymbol (Jc:FlatSymbol C J)(Hcinv:FlatSymbol J J):FlatSymbol C C:=
  fun p=>1-actualPjSymbol Jc Hcinv p

def actualNbottomSymbol (C3root:FlatSymbol T3 T3)(d2c:FlatSymbol T3 J)
    (Hcinv:FlatSymbol J J)(Jc:FlatSymbol C J):FlatSymbol T3 C:=
  fun p=>C3root p*d2c p*Hcinv p*analyticRealDual Jc p

/-- Normalized physical coefficient on the full REAL momentum cube,
opposite Fourier phase. Taking the real part is justified by the
ordinary-position reality of the ACTUAL flat symbols. -/
def physicalMomentumBox:Set Momentum:={p|∀μ,-Real.pi≤p μ ∧ p μ≤Real.pi}

def actualPhysicalFourierCoefficient {A B:Type}(F:FlatSymbol A B)
    (z:LiftVector)(a:A)(b:B):ℝ:=
  (((1/(2*Real.pi)^4:ℝ):ℂ)*
    ∫ p in physicalMomentumBox,
       Complex.exp (-Complex.I*(dotLift p z:ℂ))*F p a b).re

/-- Exactly one encoding for each lifted integer vector in [-R,R]^4.
The stronger physical route length cutoff is applied separately. -/
def boundedLiftVector (R:ℕ)(u:Fin 4→Fin (2*R+1)):LiftVector:=
  fun μ=>((u μ).val:ℤ)-(R:ℤ)

theorem boundedLiftVector_injective (R:ℕ):Function.Injective (boundedLiftVector R):=by
  intro u v h
  funext μ
  apply Fin.ext
  have hm:=congrFun h μ
  unfold boundedLiftVector at hm
  omega

section PhysicalGauge
variable {n:ℕ}[NeZero n]

def gaugeTransportEntry (U:Config n)(x:Site n)(p:List Step)(a b:Fin 3):ℝ:=
  adjColor (signedTransport U x p) a b

theorem gaugeTransportEntryActualReads (U V:Config n)(x:Site n)(p:List Step)(a b:Fin 3)
    (h:∀l∈actualRouteReads x p,U l=V l):
    gaugeTransportEntry U x p a b=gaugeTransportEntry V x p a b:=by
  unfold gaugeTransportEntry
  rw [actualTransportReads U V x p h]

def reverseGaugeRoute : List Step→List Step
  | []=>[]
  | s::p=>reverseGaugeRoute p++[reverseStep s]

theorem actualGaugeRouteEndAppend (x:Site n)(p q:List Step):
    endSigned x (p++q)=endSigned (endSigned x p) q:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>simp [endSigned,ih]

theorem actualGaugeReverseEnd (x:Site n)(p:List Step):
    endSigned (endSigned x p) (reverseGaugeRoute p)=x:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    simp only [endSigned,reverseGaugeRoute,actualGaugeRouteEndAppend]
    rw [ih]
    exact cancel_end x s

theorem actualGaugeReverseTransport (U:Config n)(x:Site n)(p:List Step):
    signedTransport U (endSigned x p) (reverseGaugeRoute p)=(signedTransport U x p)⁻¹:=by
  induction p generalizing x with
  | nil=>simp [signedTransport,endSigned,reverseGaugeRoute]
  | cons s p ih=>
    simp only [endSigned,reverseGaugeRoute,signedTransport_append,actualGaugeReverseEnd,
      signedTransport,mul_one]
    rw [ih]
    have hs:stepUnit U (stepEnd x s) (reverseStep s)=(stepUnit U x s)⁻¹:=by
      calc
        _=(stepUnit U x s)⁻¹*(stepUnit U x s*stepUnit U (stepEnd x s) (reverseStep s)):=by
          rw [←mul_assoc,inv_mul_cancel,one_mul]
        _=_:=by rw [cancel_unit,mul_one]
    rw [hs,mul_inv_rev]

theorem actualGaugeReverseTranspose (U:Config n)(x:Site n)(p:List Step)(a b:Fin 3):
    gaugeTransportEntry U (endSigned x p) (reverseGaugeRoute p) b a=
      gaugeTransportEntry U x p a b:=by
  unfold gaugeTransportEntry
  rw [actualGaugeReverseTransport]
  have h:=congrArg (fun A:Mat3=>A b a) (adjoint_inverse (signedTransport U x p))
  change (adjColor (signedTransport U x p)⁻¹ b a:ℂ)=star (adjColor (signedTransport U x p) a b:ℂ) at h
  simpa using congrArg Complex.re h

/-- One actual lifted Fourier label with its prescribed physical
path (including row/column attachment and transformed base shifts).
Cutoff acts on that literal path before row multiplication. -/
def actualPrescribedGaugePathCoefficient {A B:Type}(F:FlatSymbol A B)
    (z:LiftVector)(U:Config n)(R:ℕ)(x:Site n)(p:List Step)(a:A)(b:B)(ca cb:Fin 3):ℝ:=
  if p.length≤R then
    actualPhysicalFourierCoefficient F z a b*gaugeTransportEntry U x p ca cb else 0

theorem actualGaugeReverseRouteLength (p:List Step):(reverseGaugeRoute p).length=p.length:=by
  induction p with
  | nil=>rfl
  | cons s p ih=>simp [reverseGaugeRoute,ih]

/-- Evaluate the same real scalar coefficient under the exact reverse
physical route, not a re-chosen shortest path for its flat transpose. -/
theorem actualPrescribedGaugePathReverse {A B:Type}(F:FlatSymbol A B)
    (z:LiftVector)(U:Config n)(R:ℕ)(x:Site n)(p:List Step)(a:A)(b:B)(ca cb:Fin 3):
    actualPrescribedGaugePathCoefficient F z U R (endSigned x p) (reverseGaugeRoute p) a b cb ca=
      actualPrescribedGaugePathCoefficient F z U R x p a b ca cb:=by
  simp [actualPrescribedGaugePathCoefficient,actualGaugeReverseRouteLength,actualGaugeReverseTranspose]

/-- Same-level periodic transported entry: distinct lifted shifts,
exact canonical ordered paths, cutoff by LIFTED length, signed
coefficient from actual physical Fourier symbol, no AP sign. For an
oriented channel use its literal transformed path presentation and
base shifts as the original source requires. -/
def actualCanonicalGaugeCoefficient {A B:Type}(F:FlatSymbol A B)(U:Config n)
    (R:ℕ)(x y:Site n)(a:A)(b:B)(ca cb:Fin 3):ℝ:=
  ∑u:Fin 4→Fin (2*R+1),
    let z:=boundedLiftVector R u
    let p:=canonicalRoute z
    if p.length≤R ∧ endSigned x p=y then
      actualPhysicalFourierCoefficient F z a b*gaugeTransportEntry U x p ca cb else 0

end PhysicalGauge
end
end XuGap.ActualPhysicalFlatSymbolEntry851
#print axioms XuGap.ActualPhysicalFlatSymbolEntry851.boundedLiftVector_injective
#print axioms XuGap.ActualPhysicalFlatSymbolEntry851.gaugeTransportEntryActualReads
#print axioms XuGap.ActualPhysicalFlatSymbolEntry851.actualGaugeReverseEnd
#print axioms XuGap.ActualPhysicalFlatSymbolEntry851.actualGaugeReverseTransport
#print axioms XuGap.ActualPhysicalFlatSymbolEntry851.actualPrescribedGaugePathReverse
