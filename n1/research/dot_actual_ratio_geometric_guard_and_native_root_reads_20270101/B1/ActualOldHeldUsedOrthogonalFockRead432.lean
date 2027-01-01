import ActualOldUsedOrthogonalFockExteriorIntegral432
import ActualOldPhysicalWindowCovarianceFromColumns432

/-! Literal actual original Used Gaussian receiver of an
already computed physical signed Fock whole observer.
Actual held window precision is the genuine inverse on
one Used, including scalar 1/y. No trial physical refit.
For distinct coordinate subtypes first use the genuine
physical Used equivalence and original density reindex.
Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open OriginalActualThreeListArgumentMatrices948 XuGap.ActualExteriorCoefficientRead851
open Step17Source.Occupied.HardTwo Matrix MeasureTheory
open scoped Matrix BigOperators
noncomputable section
variable {M:ℕ+}{I G RR:Type}[Fintype I][DecidableEq I][DecidableEq G][Fintype RR]
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot M.val))]
local notation "Out"=>SignedSlot (Slot M.val)
local notation "Ext"=>ExteriorAlgebra ℂ (Out→₀ℂ)
variable (w w':Windows I G)(A A':Rows G RR)(U:Finset I)(y:ℝ)
local notation "Q"=>actualHeldLocalPrecision w A U y
local notation "Q'"=>actualHeldLocalPrecision w' A' U y
variable (O:Matrix U U ℝ)(hO:O.transpose*O=1)(hO':O*O.transpose=1)
variable (hCov:(actualUsedCoordinateWindow w' U).cov A'=
  O*((actualUsedCoordinateWindow w U).cov A)*O.transpose)
variable (hI:((actualUsedCoordinateWindow w U).cov A)*
  ((actualUsedCoordinateWindow w U).cov A)⁻¹=1)
variable (β:ℂ)(F F':(U→ℝ)→Ext)(Weight Weight':(U→ℝ)→ℂ)

/-- Exact improper/charge anti-linear reading from the
whole same actual Used observer. The physical Fock action
may be any of the actual previously defined native ones;
the exact signed coefficient/Weight transport is named. -/
theorem actualOldHeldUsedAntiFockRead432
    (Φ:Ext→+*Ext)(hΦ:∀c:ℂ,∀V:Ext,Φ(c•V)=star c•Φ V)
    (hZ:Integrable (fun x:U→ℝ=>Complex.exp (-β*(originalRealQuadratic944 Q x:ℂ)/2)) volume)
    (hF:∀z,F' (O.toLin' z)=Φ(F z))
    (hW:∀z,Weight' (O.toLin' z)=star(Weight z))
    (hMeas:∀B:Finset Out,StronglyMeasurable
      (fun z=>actualOutputCoefficient B (actualOldUsedExteriorWeighted432 Q' (star β) F' Weight' z)))
    (hInt:∀B:Finset Out,Integrable
      (fun z=>actualOutputCoefficient B (actualOldUsedExteriorWeighted432 Q β F Weight z)) volume):
    actualOldPhysicalExteriorCoefficientIntegral432 (M:=M) volume
      (actualOldUsedExteriorWeighted432 Q' (star β) F' Weight')=
      Φ(actualOldPhysicalExteriorCoefficientIntegral432 volume
        (actualOldUsedExteriorWeighted432 Q β F Weight)):=
  actualOldUsedOrthogonalAntiExteriorIntegral432 Φ hΦ Q Q' O hO
    (actualOldHeldUsedPrecisionOrthogonal432 w w' A A' U y O hO hO' hCov hI)
    β hZ F F' Weight Weight' hF hW hMeas hInt

theorem actualOldHeldUsedProperFockRead432
    (Φ:Ext→+*Ext)(hΦ:∀c:ℂ,∀V:Ext,Φ(c•V)=c•Φ V)
    (hF:∀z,F' (O.toLin' z)=Φ(F z))
    (hW:∀z,Weight' (O.toLin' z)=Weight z)
    (hMeas:∀B:Finset Out,StronglyMeasurable
      (fun z=>actualOutputCoefficient B (actualOldUsedExteriorWeighted432 Q' β F' Weight' z)))
    (hInt:∀B:Finset Out,Integrable
      (fun z=>actualOutputCoefficient B (actualOldUsedExteriorWeighted432 Q β F Weight z)) volume):
    actualOldPhysicalExteriorCoefficientIntegral432 (M:=M) volume
      (actualOldUsedExteriorWeighted432 Q' β F' Weight')=
      Φ(actualOldPhysicalExteriorCoefficientIntegral432 volume
        (actualOldUsedExteriorWeighted432 Q β F Weight)):=
  actualOldUsedOrthogonalProperExteriorIntegral432 Φ hΦ Q Q' O hO
    (actualOldHeldUsedPrecisionOrthogonal432 w w' A A' U y O hO hO' hCov hI)
    β F F' Weight Weight' hF hW hMeas hInt

end
end Step17Source.Occupied.Marked
