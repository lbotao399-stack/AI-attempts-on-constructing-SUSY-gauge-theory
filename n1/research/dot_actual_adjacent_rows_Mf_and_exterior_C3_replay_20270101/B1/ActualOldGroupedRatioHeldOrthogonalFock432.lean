import ActualOldHeldUsedOrthogonalFockRead432
import ActualOldRatioPhysicalFullBlockImageMove432
import ActualOldRatioOriginalOwnerWeightSplit432

/-! Direct actual grouped ratio scalar and same whole Used
Fock-integral covariance. Observer is the already proved
finite all-subset grouped actual one-Γ source on the same
color-saturated Used law. No individual selected color
Mayer or integrated-average reweighting. Source only. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open OriginalActualThreeListArgumentMatrices948 XuGap.ActualExteriorCoefficientRead851
open Step17Source.Occupied.HardTwo Matrix MeasureTheory
open scoped Matrix BigOperators
noncomputable section
variable {M:ℕ+}{I G RR Label Label' Block Block':Type}
 [Fintype I][DecidableEq I][DecidableEq G][Fintype RR]
 [DecidableEq Label][DecidableEq Label'][DecidableEq Block][DecidableEq Block']
local instance:NeZero M.val:=⟨M.ne_zero⟩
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
variable (S:Finset Label)(q:Label→Block)(H:Finset Block)
variable (S':Finset Label')(q':Label'→Block')(H':Finset Block')
variable (e:H≃H')(p:(U→ℝ)≃(U→ℝ))(hp:∀z,p z=O.toLin' z)
variable (a:Label→(U→ℝ)→ℂ)(a':Label'→(U→ℝ)→ℂ)
variable (W W':(U→ℝ)→ℂ)(F F':(U→ℝ)→Ext)
local notation "Weight" z=>W z*(∏b:H,
  (Complex.exp(actualOldRatioFullBlockExponent432 S q a b.val z)-1))
local notation "Weight'" z=>W' z*(∏b:H',
  (Complex.exp(actualOldRatioFullBlockExponent432 S' q' a' b.val z)-1))
variable (β:ℂ)

theorem actualOldGroupedRatioHeldProperFock432
    (Φ:Ext→+*Ext)(hΦ:∀c:ℂ,∀V:Ext,Φ(c•V)=c•Φ V)
    (hF:∀z,F'(O.toLin' z)=Φ(F z))
    (hW:∀z,W'(O.toLin' z)=W z)
    (hA:∀(b:H) z,actualOldRatioFullBlockExponent432 S' q' a' (e b).val (p z)=
      actualOldRatioFullBlockExponent432 S q a b.val z)
    (hMeas:∀B:Finset Out,StronglyMeasurable
      (fun z=>actualOutputCoefficient B (actualOldUsedExteriorWeighted432 Q' β F' (fun z=>Weight' z) z)))
    (hInt:∀B:Finset Out,Integrable
      (fun z=>actualOutputCoefficient B (actualOldUsedExteriorWeighted432 Q β F (fun z=>Weight z) z)) volume):
    actualOldPhysicalExteriorCoefficientIntegral432 (M:=M) volume
      (actualOldUsedExteriorWeighted432 Q' β F' (fun z=>Weight' z))=
      Φ(actualOldPhysicalExteriorCoefficientIntegral432 volume
        (actualOldUsedExteriorWeighted432 Q β F (fun z=>Weight z))):=by
  apply actualOldHeldUsedProperFockRead432 w w' A A' U y O hO hO' hCov hI β F F'
    (fun z=>Weight z) (fun z=>Weight' z) Φ hΦ hF _ hMeas hInt
  intro z
  rw [hW,←hp]
  congr 1
  exact actualOldRatioPhysicalFullBlockImageMove432 S q H S' q' H' e p a a' false
    (by simpa [actualOldRatioPhysicalScalarMove432] using hA) z

theorem actualOldGroupedRatioHeldAntiFock432
    (Φ:Ext→+*Ext)(hΦ:∀c:ℂ,∀V:Ext,Φ(c•V)=star c•Φ V)
    (hZ:Integrable (fun x:U→ℝ=>Complex.exp (-β*(originalRealQuadratic944 Q x:ℂ)/2)) volume)
    (hF:∀z,F'(O.toLin' z)=Φ(F z))
    (hW:∀z,W'(O.toLin' z)=star(W z))
    (hA:∀(b:H) z,actualOldRatioFullBlockExponent432 S' q' a' (e b).val (p z)=
      star(actualOldRatioFullBlockExponent432 S q a b.val z))
    (hMeas:∀B:Finset Out,StronglyMeasurable
      (fun z=>actualOutputCoefficient B (actualOldUsedExteriorWeighted432 Q' (star β) F' (fun z=>Weight' z) z)))
    (hInt:∀B:Finset Out,Integrable
      (fun z=>actualOutputCoefficient B (actualOldUsedExteriorWeighted432 Q β F (fun z=>Weight z) z)) volume):
    actualOldPhysicalExteriorCoefficientIntegral432 (M:=M) volume
      (actualOldUsedExteriorWeighted432 Q' (star β) F' (fun z=>Weight' z))=
      Φ(actualOldPhysicalExteriorCoefficientIntegral432 volume
        (actualOldUsedExteriorWeighted432 Q β F (fun z=>Weight z))):=by
  apply actualOldHeldUsedAntiFockRead432 w w' A A' U y O hO hO' hCov hI β F F'
    (fun z=>Weight z) (fun z=>Weight' z) Φ hΦ hZ hF _ hMeas hInt
  intro z
  rw [hW,←hp,star_mul]
  congr 1
  exact actualOldRatioPhysicalFullBlockImageMove432 S q H S' q' H' e p a a' true
    (by simpa [actualOldRatioPhysicalScalarMove432] using hA) z

end
end Step17Source.Occupied.Marked
