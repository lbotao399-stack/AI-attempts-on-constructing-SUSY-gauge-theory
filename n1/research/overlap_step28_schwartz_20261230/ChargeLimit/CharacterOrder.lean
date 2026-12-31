import ChargeLimit.FlowCharacter

/-! Comparison of two norms on all vectors is equivalent to
pointwise comparison on the joint character space. -/
noncomputable section
open Paper Filter MeasureTheory Set Complex WeakDual
open scoped Topology InnerProductSpace SchwartzMap FourierTransform ContDiff
namespace ChargeLimit.Heat
open Spectral
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {K : Flow E} {s t : ℝ}

namespace Comparisons
variable {A : Type} [CommCStarAlgebra A]
abbrev Character (A : Type) [CommCStarAlgebra A] := characterSpace ℂ A

lemma ext {a b : A} (h : ∀ φ : Character A, φ a = φ b) : a = b :=
  (gelfandTransform_isometry A).injective (ContinuousMap.ext h)

lemma norm_le {a : A} {C : ℝ} (hc : 0 ≤ C) (h : ∀ φ : Character A, ‖φ a‖ ≤ C) :
    ‖a‖ ≤ C := by
  rw [← (gelfandTransform_isometry A).norm_map_of_map_zero (map_zero (gelfandTransform ℂ A)) a]
  exact (ContinuousMap.norm_le _ hc).mpr h

lemma square (φ : Character A) (a : A) : φ (star a * a) = (‖φ a‖^2 : ℝ) := by
  rw [map_mul,map_star,star_def,conj_mul',ofReal_pow]

lemma factor {a b : A} (h : ∀ φ : Character A, ‖φ a‖ ≤ ‖φ b‖) :
    ∃ c : A, star b * b - star a * a = star c * c := by
  let f : C(Character A,ℂ) :=
    ⟨fun φ => (Real.sqrt (‖φ b‖^2 - ‖φ a‖^2) : ℂ),
      Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
        ((((gelfandTransform ℂ A) b).continuous.norm.pow 2).sub
          (((gelfandTransform ℂ A) a).continuous.norm.pow 2)))⟩
  let c := (gelfandStarTransform A).symm f
  refine ⟨c,ext fun φ => ?_⟩
  have he : φ c = (Real.sqrt (‖φ b‖^2 - ‖φ a‖^2) : ℂ) :=
    DFunLike.congr_fun ((gelfandStarTransform A).apply_symm_apply f) φ
  rw [map_sub,square,square,square,he,norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (h φ) 2)),ofReal_sub]

variable (ρ : A →⋆ₐ[ℂ] EndOp E)

lemma energy (a : A) (v : E) :
    (⟪v,ρ (star a * a) v⟫_ℂ).re = ‖ρ a v‖^2 := by
  rw [map_mul,map_star]
  change (⟪v,star (ρ a) (ρ a v)⟫_ℂ).re = _
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  exact inner_self_eq_norm_sq (𝕜:=ℂ) (ρ a v)

lemma difference (a b : A) (v : E) :
    (⟪v,ρ (star b * b - star a * a) v⟫_ℂ).re = ‖ρ b v‖^2 - ‖ρ a v‖^2 := by
  rw [map_sub,sub_apply,inner_sub_right,sub_re,energy,energy]

theorem compare {a b : A} (h : ∀ φ : Character A, ‖φ a‖ ≤ ‖φ b‖) (v : E) :
    ‖ρ a v‖ ≤ ‖ρ b v‖ := by
  obtain ⟨c,hc⟩ := factor h
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← sub_nonneg,← difference ρ,hc,energy]
  exact sq_nonneg _

end Comparisons
end ChargeLimit.Heat
