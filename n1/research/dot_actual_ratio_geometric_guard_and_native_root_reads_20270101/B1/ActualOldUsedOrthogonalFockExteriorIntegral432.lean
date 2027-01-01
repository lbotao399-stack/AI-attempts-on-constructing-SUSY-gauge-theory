import ActualOldUsedComplexConjugatePhysicalIntegral432

/-! Original true one-Used full finite exterior coefficient
integral. Improper signed/charge anti-linear maps mix physical
slot components BEFORE coefficient extraction; this is not
a bijection of spin ordinal labels. Same actual Weight and
normalized complex density are both conjugated at the
transformed argument. Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open OriginalActualThreeListArgumentMatrices948 XuGap.ActualExteriorCoefficientRead851
open Step17Source.Occupied.HardTwo Matrix MeasureTheory
open scoped Matrix BigOperators
noncomputable section
variable {M:ℕ+}{J:Type}[Fintype J][DecidableEq J]
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot M.val))]
local notation "Out"=>SignedSlot (Slot M.val)
local notation "Ext"=>ExteriorAlgebra ℂ (Out→₀ℂ)

def actualOldUsedExteriorWeighted432(Q:Matrix J J ℝ)(β:ℂ)
    (F:(J→ℝ)→Ext)(Weight:(J→ℝ)→ℂ)(z:J→ℝ):Ext:=
  (Weight z*actualComplexDensity Q β z)•F z

/-- Literal physical matrix orthogonal coordinate change on
all actual exterior coefficients with one scalar integrand.
No independent basis-wise measurement; this is a finite
output reconstruction of the same common integral. -/
theorem actualOldUsedExteriorCoordinateChange432(O:Matrix J J ℝ)(hO:O.transpose*O=1)
    (F:(J→ℝ)→Ext)
    (hMeas:∀A:Finset Out,StronglyMeasurable (fun z=>actualOutputCoefficient A (F z))):
    actualOldPhysicalExteriorCoefficientIntegral432 (M:=M) volume F=
      actualOldPhysicalExteriorCoefficientIntegral432 volume (fun z=>F (O.toLin' z)):=by
  apply (actualOutputBasis (O:=Out)).repr.injective
  ext A
  change actualOutputCoefficient A _=actualOutputCoefficient A _
  rw [actualOldPhysicalExteriorCoefficientIntegralRead432,actualOldPhysicalExteriorCoefficientIntegralRead432]
  have hd:=actualOldUsedOrthogonalDet432 O hO
  have hn:O.det≠0:=by intro hh;simp [hh] at hd
  have hd':|O.det⁻¹|=1:=by rw [abs_inv,hd,inv_one]
  have hi:=originalCommonComplexChange944 O hn
    (fun z=>actualOutputCoefficient A (F z)) (hMeas A)
  rw [hd',one_smul] at hi
  exact hi.symm

theorem actualOldUsedOrthogonalAntiExteriorIntegral432
    (Φ:Ext→+*Ext)(hΦ:∀c:ℂ,∀F:Ext,Φ(c•F)=star c•Φ F)
    (Q Q':Matrix J J ℝ)(O:Matrix J J ℝ)(hO:O.transpose*O=1)
    (hQ:O.transpose*Q'*O=Q)(β:ℂ)
    (hZ:Integrable (fun x:J→ℝ=>Complex.exp (-β*(originalRealQuadratic944 Q x:ℂ)/2)) volume)
    (F F':(J→ℝ)→Ext)(Weight Weight':(J→ℝ)→ℂ)
    (hF:∀z,F' (O.toLin' z)=Φ(F z))
    (hW:∀z,Weight' (O.toLin' z)=star(Weight z))
    (hMeas:∀A:Finset Out,StronglyMeasurable
      (fun z=>actualOutputCoefficient A (actualOldUsedExteriorWeighted432 Q' (star β) F' Weight' z)))
    (hInt:∀A:Finset Out,Integrable
      (fun z=>actualOutputCoefficient A (actualOldUsedExteriorWeighted432 Q β F Weight z)) volume):
    actualOldPhysicalExteriorCoefficientIntegral432 (M:=M) volume
      (actualOldUsedExteriorWeighted432 Q' (star β) F' Weight')=
      Φ(actualOldPhysicalExteriorCoefficientIntegral432 volume
        (actualOldUsedExteriorWeighted432 Q β F Weight)):=by
  rw [actualOldUsedExteriorCoordinateChange432 O hO _ hMeas]
  have he:∀z,actualOldUsedExteriorWeighted432 Q' (star β) F' Weight' (O.toLin' z)=
      Φ(actualOldUsedExteriorWeighted432 Q β F Weight z):=by
    intro z
    unfold actualOldUsedExteriorWeighted432
    rw [hF,hW,actualOldUsedOrthogonalConjDensity432 Q Q' O hO hQ β hZ,hΦ,map_mul]
  simp_rw [he]
  apply actualOldPhysicalExteriorIntegralTransport432 volume (starRingEnd ℂ) Φ hΦ _ hInt
  · intro A
    exact Complex.conjCLE.toContinuousLinearMap.integrable_comp (hInt A)
  · intro A
    exact actualOldPhysicalComplexConjIntegral432 volume _ (hInt A)

theorem actualOldUsedOrthogonalProperExteriorIntegral432
    (Φ:Ext→+*Ext)(hΦ:∀c:ℂ,∀F:Ext,Φ(c•F)=c•Φ F)
    (Q Q':Matrix J J ℝ)(O:Matrix J J ℝ)(hO:O.transpose*O=1)
    (hQ:O.transpose*Q'*O=Q)(β:ℂ)
    (F F':(J→ℝ)→Ext)(Weight Weight':(J→ℝ)→ℂ)
    (hF:∀z,F' (O.toLin' z)=Φ(F z))
    (hW:∀z,Weight' (O.toLin' z)=Weight z)
    (hMeas:∀A:Finset Out,StronglyMeasurable
      (fun z=>actualOutputCoefficient A (actualOldUsedExteriorWeighted432 Q' β F' Weight' z)))
    (hInt:∀A:Finset Out,Integrable
      (fun z=>actualOutputCoefficient A (actualOldUsedExteriorWeighted432 Q β F Weight z)) volume):
    actualOldPhysicalExteriorCoefficientIntegral432 (M:=M) volume
      (actualOldUsedExteriorWeighted432 Q' β F' Weight')=
      Φ(actualOldPhysicalExteriorCoefficientIntegral432 volume
        (actualOldUsedExteriorWeighted432 Q β F Weight)):=by
  rw [actualOldUsedExteriorCoordinateChange432 O hO _ hMeas]
  have he:∀z,actualOldUsedExteriorWeighted432 Q' β F' Weight' (O.toLin' z)=
      Φ(actualOldUsedExteriorWeighted432 Q β F Weight z):=by
    intro z
    unfold actualOldUsedExteriorWeighted432
    rw [hF,hW,actualOldUsedOrthogonalDensity432 Q Q' O hO hQ β,hΦ]
  simp_rw [he]
  exact actualOldPhysicalExteriorIntegralTransport432 volume (RingHom.id ℂ) Φ hΦ _ hInt hInt (fun _=>rfl)

end
end Step17Source.Occupied.Marked
