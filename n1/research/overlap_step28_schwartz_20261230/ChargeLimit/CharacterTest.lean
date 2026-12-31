import ChargeLimit.CharacterOrder

/-! Passing a finite difference inequality on vectors to each
character of a faithfully represented commutative C*-algebra. -/
noncomputable section
open Paper Filter MeasureTheory Set Complex WeakDual
open scoped Topology InnerProductSpace SchwartzMap FourierTransform ContDiff
namespace ChargeLimit.Heat
open Spectral
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {K : Flow E} {s t : ℝ}

namespace Comparisons
variable {A : Type} [CommCStarAlgebra A]

lemma positive_of_shift {z : ℂ} {M : ℝ}
    (h : ∀ c : ℝ, 0 ≤ c → ‖(c:ℂ) - z‖ ≤ Real.sqrt (c^2 + M^2)) : 0 ≤ z.re := by
  by_contra! hn
  have ht := neg_pos.mpr hn
  let c := (M^2 + 1) / (-z.re * 2)
  have hc : 0 ≤ c := by unfold c; positivity
  have he : c * (-z.re * 2) = M^2 + 1 := div_mul_cancel₀ _ (by positivity)
  have hk := pow_le_pow_left₀ (norm_nonneg _) (h c hc) 2
  rw [Real.sq_sqrt (by positivity),Complex.sq_norm,Complex.normSq_apply] at hk
  simp only [sub_re,ofReal_re,sub_im,ofReal_im] at hk
  nlinarith only [he,hk,sq_nonneg z.re,sq_nonneg z.im]

variable {ρ : A →⋆ₐ[ℂ] EndOp E} (hi : Isometry ρ)
include hi

theorem accretive (φ : Character A) {a : A}
    (h : ∀ v, 0 ≤ (⟪v,ρ a v⟫_ℂ).re) : 0 ≤ (φ a).re := by
  apply positive_of_shift (M:=‖ρ a‖)
  intro c hc
  have ha := NonUnitalStarAlgHom.norm_apply_le φ ((c:ℂ) • (1 : A) - a)
  rw [map_sub,map_smul,map_one,smul_eq_mul,mul_one] at ha
  refine ha.trans ?_
  rw [← hi.norm_map_of_map_zero (map_zero ρ),map_sub,map_smul,map_one]
  exact Spectral.bound _ h hc

theorem test_iff (a b : A) :
    (∀ v, ‖ρ a v‖ ≤ ‖ρ b v‖) ↔ ∀ φ : Character A, ‖φ a‖ ≤ ‖φ b‖ := by
  refine ⟨fun h φ => ?_,compare ρ⟩
  have he := accretive hi φ (a:=star b * b - star a * a) fun v => by
    rw [difference]
    exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (h v) 2)
  rw [map_sub,square,square,sub_re,ofReal_re,ofReal_re] at he
  exact le_of_sq_le_sq (sub_nonneg.mp he) (norm_nonneg _)

end Comparisons
end ChargeLimit.Heat
