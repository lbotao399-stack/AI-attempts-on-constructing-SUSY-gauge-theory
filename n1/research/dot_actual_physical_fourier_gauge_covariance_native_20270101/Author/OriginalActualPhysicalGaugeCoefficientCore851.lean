import OriginalActualPhysicalFlatCellCore851
import ActualOldLocalGaugeStoredTransportCore432

/-! Exact original gauge coefficient definitions split from
OriginalActualPhysicalFlatSymbolEntry851. When combining, import
this module instead of redeclaring the same exact definitions. -/
namespace XuGap.ActualPhysicalFlatSymbolEntry851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualNativeSignedRootedPredictor851
  ActualNativeSignedPathStokes948 ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
noncomputable section
def boundedLiftVector (R:ℕ)(u:Fin 4→Fin (2*R+1)):LiftVector:=
  fun μ=>((u μ).val:ℤ)-(R:ℤ)



variable {n:ℕ}[NeZero n]

def gaugeTransportEntry (U:Config n)(x:Site n)(p:List Step)(a b:Fin 3):ℝ:=
  adjColor (signedTransport U x p) a b


def actualPrescribedGaugePathCoefficient {A B:Type}(F:FlatSymbol A B)
    (z:LiftVector)(U:Config n)(R:ℕ)(x:Site n)(p:List Step)(a:A)(b:B)(ca cb:Fin 3):ℝ:=
  if p.length≤R then
    actualPhysicalFourierCoefficient F z a b*gaugeTransportEntry U x p ca cb else 0


def actualCanonicalGaugeCoefficient {A B:Type}(F:FlatSymbol A B)(U:Config n)
    (R:ℕ)(x y:Site n)(a:A)(b:B)(ca cb:Fin 3):ℝ:=
  ∑u:Fin 4→Fin (2*R+1),
    let z:=boundedLiftVector R u
    let p:=canonicalRoute z
    if p.length≤R ∧ endSigned x p=y then
      actualPhysicalFourierCoefficient F z a b*gaugeTransportEntry U x p ca cb else 0


end
end XuGap.ActualPhysicalFlatSymbolEntry851
