import ChargeLimit.CharacterTest

/-! Detect positivity of real parts and numerical range comparison
on the joint character space of a faithful representation. -/
noncomputable section
open Paper Filter MeasureTheory Set Complex WeakDual
open scoped Topology InnerProductSpace SchwartzMap FourierTransform ContDiff
namespace ChargeLimit.Heat
open Spectral
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {K : Flow E} {s t : ℝ}

namespace Comparisons
variable {A : Type} [CommCStarAlgebra A]
variable {ρ : A →⋆ₐ[ℂ] EndOp E}

lemma unit_test (z : ℂ) (r : ℝ) :
    ‖z‖ ≤ r ↔ ∀ c : ℂ, ‖c‖ = 1 → (c*z).re ≤ r := by
  constructor
  · intro h c hc
    refine (re_le_norm _).trans ?_
    rwa [norm_mul,hc,one_mul]
  intro h
  by_cases hz : z = 0
  · simpa [hz] using h 1 (norm_one)
  have hn := (norm_pos_iff.mpr hz).ne'
  have he : ‖star z / (‖z‖:ℂ)‖ = 1 := by
    rw [norm_div,norm_star,norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      div_self hn]
  have hh := h _ he
  rw [div_mul_eq_mul_div,star_def,conj_mul',sq,mul_div_cancel_right₀ _
    (ofReal_ne_zero.mpr hn),ofReal_re] at hh
  exact hh

lemma real_factor {a : A} (h : ∀ φ : Character A, 0 ≤ (φ a).re) :
    ∃ c : A, a + star a = star c * c := by
  let f : C(Character A,ℂ) :=
    ⟨fun φ => (Real.sqrt (2 * (φ a).re) : ℂ),
      Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
        (continuous_const.mul (Complex.continuous_re.comp
          ((gelfandTransform ℂ A) a).continuous)))⟩
  let c := (gelfandStarTransform A).symm f
  refine ⟨c,ext fun φ => ?_⟩
  have he : φ c = (Real.sqrt (2 * (φ a).re) : ℂ) :=
    DFunLike.congr_fun ((gelfandStarTransform A).apply_symm_apply f) φ
  rw [map_add,map_star,square,he,norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (mul_nonneg zero_le_two (h φ)),star_def]
  apply Complex.ext <;> simp
  ring

theorem real_iff (hi : Isometry ρ) (a : A) :
    (∀ v, 0 ≤ (⟪v,ρ a v⟫_ℂ).re) ↔ ∀ φ : Character A, 0 ≤ (φ a).re := by
  refine ⟨fun h φ => accretive hi φ h,fun h v => ?_⟩
  obtain ⟨c,he⟩ := real_factor h
  have hk := energy ρ c v
  rw [← he,map_add,map_star,add_apply,inner_add_right,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right,← star_inner_eq v (ρ a v),star_def,add_re,
    conj_re] at hk
  linarith [sq_nonneg (‖ρ c v‖)]

theorem quadratic_iff (hi : Isometry ρ) (a b : A) :
    (∀ v, ‖⟪v,ρ a v⟫_ℂ‖ ≤ (⟪v,ρ b v⟫_ℂ).re) ↔
    ∀ φ : Character A, ‖φ a‖ ≤ (φ b).re := by
  have he (c : ℂ) : (∀ v, (c*⟪v,ρ a v⟫_ℂ).re ≤ (⟪v,ρ b v⟫_ℂ).re) ↔
      ∀ φ : Character A, (c*φ a).re ≤ (φ b).re := by
    simpa only [map_sub,map_smul,sub_apply,smul_apply,inner_sub_right,inner_smul_right,
      sub_re,sub_nonneg,smul_eq_mul] using real_iff hi (b - c • a)
  constructor
  · exact fun h φ => (unit_test _ _).mpr fun c hc =>
      (he c).mp (fun v => (unit_test _ _).mp (h v) c hc) φ
  exact fun h v => (unit_test _ _).mpr fun c hc =>
    (he c).mpr (fun φ => (unit_test _ _).mp (h φ) c hc) v

end Comparisons
end ChargeLimit.Heat
