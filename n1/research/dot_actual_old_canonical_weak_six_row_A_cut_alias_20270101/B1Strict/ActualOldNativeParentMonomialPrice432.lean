import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Original Columns (2),(4), positive-degree child monomial error.
The original normalization L^w and parent shift (4/L)^j are used,
not independent reference and fitted scales. The analytic marked
read itself remains a premise. -/
noncomputable section
open scoped BigOperators
namespace ActualOldNativeParentMonomialPrice432

theorem actual_parent_scalar_price (L w : ℝ) (j : ℕ) (hL : 0<L) :
    L^w * (4/L)^j * L^(-w+(j:ℝ)-2) = (4:ℝ)^j * L^(-2:ℝ) := by
  rw [div_pow, ← Real.rpow_natCast L, div_eq_mul_inv, ← Real.rpow_neg hL.le]
  calc
    _ = (4:ℝ)^j * (L^w * L^(-(j:ℝ)) * L^(-w+(j:ℝ)-2)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hL, ← Real.rpow_add hL]
      congr 1
      ring

theorem actual_parent_positive_read_price {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L w C K V : ℝ) (j : ℕ) (hL : 0<L)
    (hC : 0≤C) (hK : 0≤K) (hV : 0≤V)
    (a : ℂ) (y : E) (ha : ‖a‖ ≤ C*(4/L)^j)
    (hy : ‖y‖ ≤ K*L^(-w+(j:ℝ)-2)*V) :
    ‖((L^w:ℝ):ℂ) • (a • y)‖ ≤ (C*K*(4:ℝ)^j)*L^(-2:ℝ)*V := by
  rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hL.le _)]
  have hh := mul_le_mul ha hy (norm_nonneg _) (by positivity)
  calc
    _ ≤ L^w * ((C*(4/L)^j)*(K*L^(-w+(j:ℝ)-2)*V)) :=
      mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hL.le _)
    _ = (C*K*V)*(L^w*(4/L)^j*L^(-w+(j:ℝ)-2)) := by ring
    _ = _ := by rw [actual_parent_scalar_price L w j hL]; ring

/-! The whole child average has exact normalized counting measure.
For the original cell, take I=Fin 4→Fin L and use the proven
cardinality L⁴. No child is replaced by another offset. -/
theorem actual_parent_mean_price {I : Type*} [Fintype I] [Nonempty I]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : I → E) (H : E) (δ : ℝ) (h : ∀ i, ‖f i-H‖≤δ) :
    ‖(((Fintype.card I : ℝ)⁻¹:ℝ):ℂ) • (∑ i, f i)-H‖ ≤ δ := by
  have hCard : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have he : (((Fintype.card I : ℝ)⁻¹:ℝ):ℂ) • (∑ _i : I, H)=H := by
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, inv_mul_cancel₀ hCard.ne', Complex.ofReal_one, one_smul]
  rw [←he, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hCard.le)]
  calc
    _ ≤ (Fintype.card I : ℝ)⁻¹ * ∑ i, ‖f i-H‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hCard.le)
    _ ≤ (Fintype.card I : ℝ)⁻¹ * ∑ _i : I, δ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _=>h i)) (inv_nonneg.mpr hCard.le)
    _ = δ := by simp [nsmul_eq_mul]

end ActualOldNativeParentMonomialPrice432
#print axioms ActualOldNativeParentMonomialPrice432.actual_parent_scalar_price
#print axioms ActualOldNativeParentMonomialPrice432.actual_parent_positive_read_price
#print axioms ActualOldNativeParentMonomialPrice432.actual_parent_mean_price

noncomputable section
namespace ActualOldNativeParentMonomialPrice432
open scoped BigOperators
theorem actual_parent_original_child_mean {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (L : ℕ) (hL : 0<L)
    (f : (Fin 4→Fin L) → E) (H : E) (δ : ℝ) (h : ∀ i, ‖f i-H‖≤δ) :
    ‖((((L:ℝ)^4)⁻¹:ℝ):ℂ) • (∑ i, f i)-H‖ ≤ δ := by
  letI : Nonempty (Fin 4→Fin L) := ⟨fun _=>⟨0,hL⟩⟩
  simpa [Fintype.card_fun] using actual_parent_mean_price f H δ h
end ActualOldNativeParentMonomialPrice432
#print axioms ActualOldNativeParentMonomialPrice432.actual_parent_original_child_mean
