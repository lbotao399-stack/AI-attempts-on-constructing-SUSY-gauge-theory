import ActualOldPhysicalFockExteriorCoefficientTransport432
import ActualOldSignedReverseWholeOuterRawReference432
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Finite actual exterior basis rebind through one complete
scalar integration. The scalar law is REAL here (the original
outer reverse reference, or its exact RHS positive weights).
For the INNER complex Gaussian, incorporate its actual
density and Weight in the integrand and supply their physical
semilinear equality; never replace it with a real measure.
Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
open OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851
open MeasureTheory
open scoped BigOperators
noncomputable section
variable {M:ℕ+}{Ω:Type*}[MeasurableSpace Ω]
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot M.val))]
local notation "O"=>SignedSlot (Slot M.val)
local notation "Ext"=>ExteriorAlgebra ℂ (O→₀ℂ)
variable (μ:Measure Ω)

def actualOldPhysicalExteriorCoefficientIntegral432(F:Ω→Ext):Ext:=
  ∑A:Finset O,(∫ω,actualOutputCoefficient A (F ω)∂μ)•actualOutputBasis A

theorem actualOldPhysicalExteriorCoefficientIntegralRead432(F:Ω→Ext)(B:Finset O):
    actualOutputCoefficient B (actualOldPhysicalExteriorCoefficientIntegral432 μ F)=
      ∫ω,actualOutputCoefficient B (F ω)∂μ:=by
  classical
  unfold actualOldPhysicalExteriorCoefficientIntegral432
  simp [actualOutputCoefficient,map_sum,map_smul,smul_eq_mul,Module.Basis.coord_apply]

theorem actualOldPhysicalComplexConjIntegral432(f:Ω→ℂ)(hf:Integrable f μ):
    (∫ω,star (f ω)∂μ)=star (∫ω,f ω∂μ):=by
  exact (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hf)

theorem actualOldPhysicalExteriorIntegralTransport432
    (σ:ℂ→+*ℂ)(Φ:Ext→+*Ext)
    (hσ:∀c:ℂ,∀F:Ext,Φ(c•F)=σ c•Φ F)
    (F:Ω→Ext)(hInt:∀A:Finset O,Integrable (fun ω=>actualOutputCoefficient A (F ω)) μ)
    (hMapInt:∀A:Finset O,Integrable (fun ω=>σ(actualOutputCoefficient A (F ω))) μ)
    (hMap:∀A:Finset O,(∫ω,σ(actualOutputCoefficient A (F ω))∂μ)=
      σ(∫ω,actualOutputCoefficient A (F ω)∂μ)):
    actualOldPhysicalExteriorCoefficientIntegral432 μ (fun ω=>Φ(F ω))=
      Φ(actualOldPhysicalExteriorCoefficientIntegral432 μ F):=by
  apply (actualOutputBasis (O:=O)).repr.injective
  ext B
  change actualOutputCoefficient B _=actualOutputCoefficient B _
  rw [actualOldPhysicalExteriorCoefficientIntegralRead432]
  simp_rw [actualOldPhysicalExteriorCoefficientMove432 σ Φ hσ]
  rw [integral_finset_sum _ (fun A _=>(hMapInt A).mul_const _)]
  simp only [integral_mul_const,hMap,actualOldPhysicalExteriorCoefficientIntegralRead432]

/-- This is the exact anti-linear physical improper signed
Fock coefficient integral map. No Pfaffian division or
numerical positivity needed for the sign identity. -/
theorem actualOldPhysicalImproperFockIntegral432
    (R:Matrix (Slot M.val) (Slot M.val) ℂ)(F:Ω→Ext)
    (hInt:∀A:Finset O,Integrable (fun ω=>actualOutputCoefficient A (F ω)) μ):
    actualOldPhysicalExteriorCoefficientIntegral432 μ (fun ω=>actualOldPhysicalImproperFockExterior432 R (F ω))=
      actualOldPhysicalImproperFockExterior432 R (actualOldPhysicalExteriorCoefficientIntegral432 μ F):=by
  apply actualOldPhysicalExteriorIntegralTransport432 μ (starRingEnd ℂ) _
    (actualOldPhysicalImproperFockSmul432 R) F hInt
  · intro A
    exact Complex.conjCLE.toContinuousLinearMap.integrable_comp (hInt A)
  · intro A
    exact actualOldPhysicalComplexConjIntegral432 μ _ (hInt A)

theorem actualOldPhysicalProperFockIntegral432
    (R:Matrix (Slot M.val) (Slot M.val) ℂ)(F:Ω→Ext)
    (hInt:∀A:Finset O,Integrable (fun ω=>actualOutputCoefficient A (F ω)) μ):
    actualOldPhysicalExteriorCoefficientIntegral432 μ (fun ω=>actualOldPhysicalProperFockExterior432 R (F ω))=
      actualOldPhysicalProperFockExterior432 R (actualOldPhysicalExteriorCoefficientIntegral432 μ F):=
  actualOldPhysicalExteriorIntegralTransport432 μ (RingHom.id ℂ) _
    (actualOldPhysicalProperFockSmul432 R) F hInt hInt (fun _=>rfl)

end
end Step17Source.Occupied.Marked
