import XuGap.FilledBasic

/-!
# A calendar of block ratios and raw bounds

d is the logarithm of M₀,ₗ. A positive separation constant c
will pay the mixed terms at large levels. P prices nonlinear
orders and T prices linear transport, including scalar output.
-/

noncomputable section
open Real
namespace XuGap.Filled

structure Scale where
  d : ℕ → ℝ
  P : ℕ → ℝ
  T : ℕ → ℝ
  c : ℝ
  δ : ℝ
  κ : ℝ
  p : ℝ
  F : ℝ
  U : ℝ
  mono : Monotone d
  lower : ∀ l : ℕ, (l:ℝ) * log 3 ≤ d l
  shifts : ∀ l, d (l+1) ≤ F * (1 + d l)
  linear : ∀ l, log (4*(1+T l)) ≤ F * (1 + d l)
  poly : ∀ l, P l ≤ U * exp (δ * d l)
  hc : 0 < c
  hd : 0 ≤ δ
  hk : 0 ≤ κ
  hp : 0 ≤ p
  hF : 0 ≤ F
  hU : 0 ≤ U
  hP : ∀ l, 0 ≤ P l
  hT : ∀ l, 0 ≤ T l

variable (S : Scale)

def Scale.A (l : ℕ) : ℝ := S.c * exp ((19 / 20) * S.d l)

def Scale.a (l : ℕ) : ℝ := 2 * S.δ * S.d l

def Scale.H (l : ℕ) : ℝ := S.κ * S.d l

theorem Scale.nonneg (l : ℕ) : 0 ≤ S.d l :=
  (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num : (1:ℝ) ≤ 3))).trans (S.lower l)

theorem Scale.apos (l : ℕ) : 0 ≤ S.a l :=
  mul_nonneg (mul_nonneg (by norm_num) S.hd) (S.nonneg l)

theorem Scale.Hpos (l : ℕ) : 0 ≤ S.H l := mul_nonneg S.hk (S.nonneg l)

theorem Scale.Hmono : Monotone S.H :=
  fun _ _ h => mul_le_mul_of_nonneg_left (S.mono h) S.hk

/-- A finite onset, chosen before both the period and the cutoff. -/
structure Onset (S : Scale) where
  start : ℕ
  K : ℝ
  hK : 1 ≤ K
  early : ∀ l < start, S.T l + 2 ≤ K
  decay : ∀ l ≥ start, S.a l ≤ S.A l
  volume : ∀ l ≥ start, 5 * S.d l ≤ S.A l
  reserve : ∀ l ≥ start, 2 * S.p * S.H (l+1) + log (4*(1+S.T l)) ≤ S.A l

#print axioms XuGap.Filled.Scale
#print axioms XuGap.Filled.Scale.A
#print axioms XuGap.Filled.Scale.a
#print axioms XuGap.Filled.Scale.H
#print axioms XuGap.Filled.Scale.nonneg
#print axioms XuGap.Filled.Scale.apos
#print axioms XuGap.Filled.Scale.Hpos
#print axioms XuGap.Filled.Scale.Hmono
#print axioms XuGap.Filled.Onset

end XuGap.Filled
