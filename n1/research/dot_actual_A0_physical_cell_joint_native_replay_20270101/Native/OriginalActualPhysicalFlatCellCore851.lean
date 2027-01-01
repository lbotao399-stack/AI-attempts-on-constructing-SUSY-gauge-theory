import OriginalActualNativeCanonicalLiftPath851
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Exact physical momentum/alias/cell definitions and physical Fourier
coefficient extracted from OriginalActualPhysicalFlatSymbolEntry851.
The larger source must import this module instead of redeclaring them. -/
namespace XuGap.ActualPhysicalFlatSymbolEntry851
open ActualNativeCanonicalLiftPath851 MeasureTheory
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


/-- Normalized physical coefficient on the full REAL momentum cube,
opposite Fourier phase. Taking the real part is justified by the
ordinary-position reality of the ACTUAL flat symbols. -/
def physicalMomentumBox:Set Momentum:={p|∀μ,-Real.pi≤p μ ∧ p μ≤Real.pi}

def actualPhysicalFourierCoefficient {A B:Type}(F:FlatSymbol A B)
    (z:LiftVector)(a:A)(b:B):ℝ:=
  (((1/(2*Real.pi)^4:ℝ):ℂ)*
    ∫ p in physicalMomentumBox,
       Complex.exp (-Complex.I*(dotLift p z:ℂ))*F p a b).re


end
end XuGap.ActualPhysicalFlatSymbolEntry851
