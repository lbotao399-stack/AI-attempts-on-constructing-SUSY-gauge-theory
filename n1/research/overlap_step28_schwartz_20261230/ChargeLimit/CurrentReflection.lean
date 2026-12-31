import ChargeLimit.OddTime
import ChargeLimit.TimeUnsmeared

/-! From the sign in the current reflection and one smooth tensor
test to the entire positive Hankel form. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace ChargeLimit.VacuumSign
variable {s t h L M : ℝ} {n m : ℕ} {f g : ℝ → ℝ}
variable {N : ℕ} {R B C D J : ℝ}
variable {χ ζ : Profile} {j : Current} {H : ℝ → ℝ}
variable {a b c e Φ : ℝ} {P : ℝ → ℝ}
variable {φ ψ : Profile} {g₄ : Current}

def reflectedPair (φ : Profile) (g₄ : Current) (R u : ℝ) :=
  -pair (scale φ R) g₄ (-u)

def Reflection (φ : Profile) (g₄ : Current) : Prop :=
  ∀ R, 1 ≤ R → Smeared (reflectedPair φ g₄ R)

namespace Inversion
variable (d : Inversion g₄) (p : Shape φ)
include d p

theorem pair_eq (hR : 0 < R) (ht : 0 < t) :
    reflectedPair φ g₄ R t = R^3 * panel (corr φ) (oddTime g₄) R t := by
  obtain ⟨B,hB⟩ := p.window
  obtain ⟨hc,hk⟩ := hB.scaled hR
  have he (z : Space) : scale (corr φ) R (-z) = scale (corr φ) R z := by
    rw [scale,scale,smul_neg,corr_even]
  rw [reflectedPair,pair_panel p hR (d.cont_neg ht),← mul_neg,panel,panel,
    d.reflected he hc hk ht]

lemma panel_odd (hR : 0 < R) (ht : 0 < t) :
    panel (corr φ) g₄ R t = panel (corr φ) (oddTime g₄) R t := by
  have he := d.pair_eq p hR ht
  rw [reflectedPair,pair_panel p hR (d.cont_neg ht)] at he
  have hw (z : Space) : scale (corr φ) R (-z) = scale (corr φ) R z := by
    rw [scale,scale,smul_neg,corr_even]
  unfold panel at he
  rw [d.mirror hw ht,mul_neg,neg_neg] at he
  exact mul_left_cancel₀ (pow_ne_zero 3 hR.ne') he

lemma pair_cont (hR : 0 < R) : ContinuousOn (reflectedPair φ g₄ R) (Ioi 0) := by
  obtain ⟨B,hB⟩ := p.window
  obtain ⟨hc,hk⟩ := hB.scaled hR
  exact (continuousOn_const (c:=R^3) |>.mul (read_cont d.symmetric hc hk)).congr
    (fun _ ht => d.pair_eq p hR ht)

theorem hankel (q : Reflection φ g₄) (hR : 1 ≤ R) :
    Hankel (panel (corr φ) (oddTime g₄) R) := by
  intro n t ht w
  have hr := zero_lt_one.trans_le hR
  have hu := (q R hR).hankel (d.pair_cont p hr) n t ht w
  apply nonneg_of_mul_nonneg_right _ (pow_pos hr 3)
  refine hu.trans_eq ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [d.pair_eq p hr (add_pos (ht i) (ht j))]
  ring

end Inversion

theorem reflection_limit {X : Type*} {l : Filter X} [l.NeBot]
    (v ε : X → ℝ → (ℝ → ℝ) → ℝ)
    (he : ∀ R, 1 ≤ R → ∀ k, TimeTest k → Tendsto (fun i => ε i R k) l (𝓝 0))
    (hv : ∀ R, 1 ≤ R → ∀ k, TimeTest k →
      Tendsto (fun i => v i R k) l (𝓝 (cross (reflectedPair φ g₄ R) k k)))
    (hp : ∀ R, 1 ≤ R → ∀ k, TimeTest k → ∀ᶠ i in l, -ε i R k ≤ v i R k) :
    Reflection φ g₄ := by
  intro R hR k hk
  simpa using le_of_tendsto_of_tendsto (he R hR k hk).neg (hv R hR k hk) (hp R hR k hk)

end ChargeLimit.VacuumSign
