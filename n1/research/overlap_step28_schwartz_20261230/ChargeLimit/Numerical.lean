import ChargeLimit.SmoothGraph

/-! Numerical half-spaces on an invariant differentiability domain
imply Fourier support in their intersection. The signs here convert
a covariant generator to the contravariant Fourier variable. -/
noncomputable section
open Paper Filter MeasureTheory WeakDual Complex
open scoped Topology InnerProductSpace
namespace ChargeLimit.Spectral

def weight (q : Fin 4 → ℂ) (p : Fin 4 → ℝ) : ℂ :=
  ∑ μ, q μ * (metric μ * p μ : ℝ)

namespace Rep.Core
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {R : Rep H} {D : Submodule ℂ H} (C : R.Core D)

def Admissible (p : Fin 4 → ℝ) : Prop :=
  ∀ q, C.Nonnegative q → 0 ≤ (weight q p).re

lemma halfspace {φ : R.Character} {p : Fin 4 → ℝ} {f : Test} (hf : HasCompactSupport (⇑f))
    (hn : φ (R.A f) ≠ 0)
    (h : ∀ μ, φ (R.B f μ) = (metric μ * p μ : ℝ) * φ (R.A f)) : C.Admissible p := by
  intro q hq
  have he : φ (R.slopeOp f q) = weight q p * φ (R.A f) := by
    simp only [slopeOp,map_sum,map_smul,h,smul_eq_mul,weight,Finset.sum_mul,mul_assoc]
  have hs := R.accretive φ (star (R.A f) * R.slopeOp f q) (by
    intro v
    change 0 ≤ (⟪v,star (R.A f).val ((R.slopeOp f q).val v)⟫_ℂ).re
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
    exact C.positive q hf hq v)
  have hmul (a b : ℂ) : star a * (b * a) = (normSq a : ℂ) * b := by
    rw [← mul_conj,Complex.star_def]
    ring
  rw [map_mul,map_star,he,hmul,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at hs
  exact nonneg_of_mul_nonneg_right hs (normSq_pos.mpr hn)

theorem support (f : Test)
    (h : ∀ p : Fin 4 → ℝ, C.Admissible p → ∫ x : X, exp (I * lorentzForm p x) * f x = 0)
    (v : H) : (∫ x : X, f x • R.U x v) = 0 := by
  have ha : R.A f = 0 := by
    refine R.characters_separate fun φ => ?_
    by_contra hn
    obtain ⟨g,hg,hm⟩ := R.detect hn
    obtain ⟨p,hw,hp⟩ := R.wave φ hg hm
    exact hn ((R.symbol hw hg hm f).trans (h p (C.halfspace hg hm hp)))
  rw [← R.A_apply,ha]
  rfl

end Rep.Core
end ChargeLimit.Spectral
