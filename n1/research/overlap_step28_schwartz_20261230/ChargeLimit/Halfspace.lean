import ChargeLimit.MomentumCell
import ChargeLimit.ApproximateUnit
import ChargeLimit.AccretiveTest

/-! Equivalence of numerical inequalities on an invariant differentiable
core with distributional spectral support in the corresponding half-space.
Characters killing all compact smears are handled before taking any
derivative of a character. -/
noncomputable section
open Paper MeasureTheory Filter Complex WeakDual
open scoped InnerProductSpace Topology
namespace ChargeLimit.Spectral.Rep
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (R : Rep H)

def Supported (S : (Fin 4 → ℝ) → Prop) : Prop :=
  ∀ f : Test, (∀ p : Fin 4 → ℝ, S p → (∫ x : X, exp (I * lorentzForm p x) * f x) = 0) →
    ∀ v : H, (∫ x : X, f x • R.U x v) = 0

def Half (q : Fin 4 → ℂ) (p : Fin 4 → ℝ) : Prop := 0 ≤ (weight q p).re

lemma character_half (q : Fin 4 → ℂ) (hs : R.Supported (Half q))
    {φ : R.Character} {p : Fin 4 → ℝ} (hw : R.Wave φ p)
    {g : Test} (hg : HasCompactSupport (⇑g)) (hn : φ (R.A g) ≠ 0) : Half q p := by
  by_contra! he
  obtain ⟨f,hf,hz⟩ := outside_plane q (lt_of_not_ge he)
  have ha : R.A f = 0 := Subtype.ext (ContinuousLinearMap.ext (hs f hz))
  rw [← R.symbol hw hg hn,ha,map_zero] at hf
  exact zero_ne_one hf

lemma symbol_nonneg (q : Fin 4 → ℂ) (hs : R.Supported (Half q))
    {g : Test} (hg : HasCompactSupport (⇑g)) (φ : R.Character) :
    0 ≤ (φ (star (R.A g) * R.slopeOp g q)).re := by
  rw [map_mul,map_star]
  by_cases hn : φ (R.A g) = 0
  · simp [hn]
  obtain ⟨p,hw,hp⟩ := R.wave φ hg hn
  have hq := R.character_half q hs hw hg hn
  have he : φ (R.slopeOp g q) = weight q p * φ (R.A g) := by
    simp only [slopeOp,map_sum,map_smul,hp,smul_eq_mul,weight,Finset.sum_mul,mul_assoc]
  have he' (x y : ℂ) : star x * (y*x) = (normSq x:ℂ) * y := by
    rw [← mul_conj,star_def]
    ring
  rw [he,he',mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  exact mul_nonneg (normSq_nonneg _) hq

namespace Core
variable {R : Rep H} {D : Submodule ℂ H} (C : R.Core D)

lemma smoothed_positive (q : Fin 4 → ℂ) (hs : R.Supported (Half q))
    {g : Test} (hg : HasCompactSupport (⇑g)) (v : D) :
    0 ≤ (⟪R.smear g v,R.smear g (C.combine q v)⟫_ℂ).re := by
  have hp := (R.accretive_iff _).mpr (R.symbol_nonneg q hs hg) (v:H)
  change 0 ≤ (⟪(v:H), star (R.A g).val ((R.slopeOp g q).val v)⟫_ℂ).re at hp
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    C.slope_apply q hg] at hp
  exact hp

theorem halfspace_iff (q : Fin 4 → ℂ) : R.Supported (Half q) ↔ C.Nonnegative q := by
  constructor
  · intro hs v
    have ht := ((R.approximate v).inner (𝕜:=ℂ) (R.approximate (C.combine q v)))
    exact ge_of_tendsto (continuous_re.continuousAt.tendsto.comp ht)
      (Eventually.of_forall fun n => C.smoothed_positive q hs (mollifier_compact n) v)
  · intro h f hf v
    exact C.support f (fun p hp => hf p (hp q h)) v

end Core
end ChargeLimit.Spectral.Rep
