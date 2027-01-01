import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Complex.Basic

/-! Original radial-type reference operator: finite algebraic
projector resolution and positive scale inverses. The actual radial
type population and physical scale ratios enter the native target
registration. No individual Raw word count is used. -/
noncomputable section
open scoped BigOperators Classical
namespace ActualOldNativeRadialReferenceCore432
variable {I : Type} [Fintype I]
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

def typeReference (P : I → Module.End ℂ V) (a : I → ℂ) : Module.End ℂ V :=
  ∑ i, a i • P i

theorem actual_type_reference_leftInv432
    (P : I → Module.End ℂ V) (a : I → ℂ)
    (hSum : ∀ x, (∑ i, P i x)=x)
    (hOrth : ∀ i j x, P i (P j x)=if i=j then P i x else 0)
    (ha : ∀ i, a i ≠ 0) (x : V) :
    typeReference P (fun i=> (a i)⁻¹) (typeReference P a x)=x := by
  unfold typeReference
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,Finset.smul_sum]
  calc
    _ = ∑ i : I, P i x := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · rw [hOrth i i x,if_pos rfl,smul_smul,mul_inv_cancel₀ (ha i),one_smul]
      · intro j _ hji
        rw [hOrth j i x,if_neg hji,smul_zero,smul_zero]
      · simp
    _ = x := hSum x

theorem actual_type_reference_norm432
    (P : I → Module.End ℂ V) (a : I → ℂ)
    (hSum : ∀ x, (∑ i, P i x)=x)
    (hOrth : ∀ i j x, P i (P j x)=if i=j then P i x else 0)
    (ha : ∀ i, a i ≠ 0) (K : I → ℝ) (B : ℝ)
    (hB : 0≤B) (hK : ∀ i, 0≤K i)
    (hProj : ∀ i x, ‖P i x‖≤K i*‖x‖)
    (hInv : ∀ i, ‖(a i)⁻¹‖≤B) (x : V) :
    ‖x‖ ≤ (B*(∑ i,K i))*‖typeReference P a x‖ := by
  let y := typeReference P a x
  have h := actual_type_reference_leftInv432 P a hSum hOrth ha x
  conv_lhs => rw [← h]
  change ‖typeReference P (fun i=> (a i)⁻¹) y‖ ≤ _
  rw [typeReference,LinearMap.sum_apply]
  calc
    _ ≤ ∑ i : I, ‖(a i)⁻¹ • P i y‖ := norm_sum_le _ _
    _ ≤ ∑ i : I, B*(K i*‖y‖) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      exact mul_le_mul (hInv i) (hProj i y) (norm_nonneg _) hB
    _ = _ := by rw [←Finset.mul_sum,←Finset.sum_mul,mul_assoc]

end ActualOldNativeRadialReferenceCore432
#print axioms ActualOldNativeRadialReferenceCore432.actual_type_reference_leftInv432
#print axioms ActualOldNativeRadialReferenceCore432.actual_type_reference_norm432
