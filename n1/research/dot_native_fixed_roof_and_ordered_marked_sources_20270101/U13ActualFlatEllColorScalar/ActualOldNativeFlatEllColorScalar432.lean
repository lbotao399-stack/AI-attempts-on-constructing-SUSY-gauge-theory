import ActualOldRegisteredOrdinaryInputCoreUnified432
import XuGap.ActualU1AdjointAlgebraU01
/-! Actual old flat copied contour coefficient has scalar color
structure: canonical signed physical path transport is identity, so
the original Fourier alias sum is multiplied by one color delta. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeCanonicalLiftPath851
 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]
theorem actualOldNativeFlatAdjColor432(c d:Fin 3):
    adjColor (1:SU2) c d=if c=d then 1 else 0:=by
  simp only [adjColor_eq_colorCoeff,fund_one,one_mul,star_one,mul_one,colorCoeff_basis]
theorem actualOldNativeFlatSignedTransport432(x:Site n)(p:List Step):
    signedTransport (fun _=>1) x p=1:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>cases s <;> simp [signedTransport,stepUnit,ih]
def actualOldNativeFlatCanonicalCoefficient432 {A B:Type}(F:FlatSymbol A B)(R:ℕ)
    (x y:Site n)(a:A)(b:B):ℝ:=
  ∑u:Fin 4→Fin (2*R+1),
    let z:=boundedLiftVector R u
    let p:=canonicalRoute z
    if p.length≤R ∧ endSigned x p=y then actualPhysicalFourierCoefficient F z a b else 0
theorem actualOldNativeFlatCanonicalCoefficientColor432 {A B:Type}(F:FlatSymbol A B)(R:ℕ)
    (x y:Site n)(a:A)(b:B)(c d:Fin 3):
    actualCanonicalGaugeCoefficient F (fun _=>1) R x y a b c d=
      (if c=d then 1 else 0)*actualOldNativeFlatCanonicalCoefficient432 F R x y a b:=by
  unfold actualCanonicalGaugeCoefficient actualOldNativeFlatCanonicalCoefficient432
  simp only [gaugeTransportEntry,actualOldNativeFlatSignedTransport432,actualOldNativeFlatAdjColor432]
  by_cases hc:c=d <;> simp [hc]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFlatAdjColor432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFlatSignedTransport432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFlatCanonicalCoefficientColor432
