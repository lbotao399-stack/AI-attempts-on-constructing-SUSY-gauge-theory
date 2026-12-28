import XuGap.ActualRefinedOddBand
import XuGap.ActualOriginalPositiveColumn
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {D:Submodule ℂ H} (A B:Spatial→Module.End ℂ D) (P:H→ₗ[ℂ] D)
  (hAdj:∀ x (u v:D),⟪(A x u:H),(v:H)⟫_ℂ=⟪(u:H),(B x v:H)⟫_ℂ)
omit [CompleteSpace H] in
include hAdj in
theorem actualOddPair_form (x y:Spatial) (v:H):
    ⟪(A x (P v):H),(A y (P v):H)⟫_ℂ+⟪(B y (P v):H),(B x (P v):H)⟫_ℂ=
      ⟪(P v:H),((B x*A y+A y*B x) (P v):H)⟫_ℂ:=by
  have hBA (z:Spatial) (u w:D):⟪(B z u:H),(w:H)⟫_ℂ=⟪(u:H),(A z w:H)⟫_ℂ:=by
    rw [←inner_conj_symm,←hAdj,inner_conj_symm]
  rw [hAdj,hBA]
  simp only [LinearMap.add_apply,Module.End.mul_apply,Submodule.coe_add,inner_add_right]

variable {M N R:ℝ} (hM:0≤M) (hN:0≤N)
  (hA:∀ x (v:H),‖A x (P v)‖≤M*‖v‖)
  (hB:∀ x (v:H),‖B x (P v)‖≤N*‖v‖)
def actualGeneralOddColumn (x:Spatial) :H→L[ℂ] H :=
  (D.subtype.comp ((A x).comp P)).mkContinuous M (hA x)
def actualGeneralOddAdjColumn (x:Spatial) :H→L[ℂ] H :=
  (D.subtype.comp ((B x).comp P)).mkContinuous N (hB x)
include hAdj in
def actualGeneralOddBand
    (hContA:∀ v:H,Continuous (fun x=>(A x (P v):H)))
    (hContB:∀ v:H,Continuous (fun x=>(B x (P v):H)))
    (hLocal:∀ x y,R<‖y-x‖→B x*A y+A y*B x=0):OddBand H R M N where
  A:=actualGeneralOddColumn A P hA
  B:=actualGeneralOddAdjColumn B P hB
  contA:=hContA
  contB:=hContB
  boundA:=fun x=>ContinuousLinearMap.opNorm_le_bound _ hM (hA x)
  boundB:=fun x=>ContinuousLinearMap.opNorm_le_bound _ hN (hB x)
  locality:=fun x y hxy v=>by
    change ⟪(A x (P v):H),(A y (P v):H)⟫_ℂ+
      ⟪(B y (P v):H),(B x (P v):H)⟫_ℂ=0
    rw [actualOddPair_form A B P hAdj x y v,hLocal x y hxy,LinearMap.zero_apply,Submodule.coe_zero,inner_zero_right]

omit [CompleteSpace H] in
theorem actualGeneralOddBand_refined {K:ℝ} (hK:0≤K) (hP:∀ v:H,‖P v‖≤‖v‖)
    (hContA:∀ v:H,Continuous (fun x=>(A x (P v):H)))
    (hContB:∀ v:H,Continuous (fun x=>(B x (P v):H)))
    (hLocal:∀ x y,R<‖y-x‖→B x*A y+A y*B x=0)
    (hAnti:∀ x y (v:H),‖⟪(P v:H),((B x*A y+A y*B x) (P v):H)⟫_ℂ‖≤K*‖P v‖^2):
    ∀ (x y:Spatial) (v:H),
      ‖⟪(actualGeneralOddBand A B P hAdj hM hN hA hB hContA hContB hLocal).A x v,
        (actualGeneralOddBand A B P hAdj hM hN hA hB hContA hContB hLocal).A y v⟫_ℂ+
        ⟪(actualGeneralOddBand A B P hAdj hM hN hA hB hContA hContB hLocal).B y v,
        (actualGeneralOddBand A B P hAdj hM hN hA hB hContA hContB hLocal).B x v⟫_ℂ‖≤K*‖v‖^2:=by
  intro x y v
  change ‖⟪(A x (P v):H),(A y (P v):H)⟫_ℂ+⟪(B y (P v):H),(B x (P v):H)⟫_ℂ‖≤_
  rw [actualOddPair_form A B P hAdj]
  exact (hAnti x y v).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hP v) _) hK)

#print axioms XuGap.actualOddPair_form
#print axioms XuGap.actualGeneralOddBand
#print axioms XuGap.actualGeneralOddBand_refined
end XuGap
