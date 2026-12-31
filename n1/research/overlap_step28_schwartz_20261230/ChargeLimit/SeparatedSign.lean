import ChargeLimit.FluxSign
import ChargeLimit.TimeOddJet
import ChargeLimit.CurrentShape

/-! The sign criterion stated directly on the separated fourth
component, the side reading and smooth reflected tests. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace ChargeLimit.VacuumSign
variable {s t L M : ℝ} {n m : ℕ} {f g : ℝ → ℝ}
variable {N : ℕ} {R B C D J : ℝ}
variable {χ ζ : Profile} {j : Current} {H : ℝ → ℝ}
variable {a b c e Φ : ℝ} {P : ℝ → ℝ}
variable {φ ψ : Profile} {g₄ : Current}

lemma response_congr (ha : 0 < a) (hab : a < b)
    (he : ∀ t, 0 < t → f t = g t) (P : ℝ → ℝ) :
    response f P a b = response g P a b := by
  have hx : edge f a b = edge g a b := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hab.le] at hx
    rw [he x (ha.trans_le hx.1)]
  rw [response,response,hx]

/-- No charge operator, rotation chart, boundary field, Wightman
positivity or spectrum datum is part of these inputs. -/
structure Separated (n : ℕ) (ζ : Profile) (g₄ : Current) (P : ℝ → ℝ)
    (Φ C D : ℝ) : Prop where
  order : 5 ≤ n
  local_test : Local ζ
  even : ∀ z, ζ (-z) = ζ z
  inversion : Inversion g₄
  near : Growth g₄ C
  far : Regular n g₄ D
  side : Continuous P
  weak : ∀ a b, 0 < a → a < b → response (read ζ g₄) P a b = -Φ

namespace Separated
variable (h : Separated n ζ g₄ P Φ C D) (q : Reflection φ g₄)
include h

lemma shells : Shells (read ζ (oddTime g₄)) P Φ := by
  refine ⟨read_cont h.inversion.symmetric h.local_test.cont h.local_test.compact,h.side,
    fun a b ha hab => ?_⟩
  rw [response_congr ha hab (fun _ ht => h.inversion.odd_integral h.even h.local_test ht),
    h.weak a b ha hab]

include q

theorem tested (p : Shape φ) :
    ∃ B, Tested n (corr φ) ζ (oddTime g₄) P Φ B C D := by
  obtain ⟨B,hB⟩ := p.window
  exact ⟨B,h.order,hB,h.local_test,h.inversion.growth h.near,h.inversion.outer h.far,
    fun _ hr => h.inversion.hankel p q hr,h.shells⟩

theorem sign (p : Shape φ) : 0 ≤ Φ := by
  obtain ⟨_,ht⟩ := h.tested q p
  exact ht.outward

theorem rate (p : Shape φ) (hj : Jet (n-1) P (Icc 0 n) J) :
    ∃ K : ℝ, ∀ R, 1 ≤ R → ∀ t, 1 ≤ t →
      0 ≤ panel (corr φ) g₄ R t ∧
        panel (corr φ) g₄ R t ≤ Φ/2 + K / R^(exponent n 3) := by
  obtain ⟨B,ht⟩ := h.tested q p
  refine ⟨J + (mass (corr φ) * D + (2^n-1)*(B*C * cost)),fun R hR t hu => ?_⟩
  have hr := zero_lt_one.trans_le hR
  have hp := zero_lt_one.trans_le hu
  have he := h.inversion.pair_eq p hr hp
  rw [reflectedPair,pair_panel p hr (h.inversion.cont_neg hp)] at he
  have hw (z : Space) : scale (corr φ) R (-z) = scale (corr φ) R z := by
    rw [scale,scale,smul_neg,corr_even]
  unfold panel at he
  rw [h.inversion.mirror hw hp,mul_neg,neg_neg] at he
  rw [show panel (corr φ) g₄ R t = panel (corr φ) (oddTime g₄) R t from
    mul_left_cancel₀ (pow_ne_zero 3 hr.ne') he]
  exact ht.rate hj hR hu

end Separated
end ChargeLimit.VacuumSign
