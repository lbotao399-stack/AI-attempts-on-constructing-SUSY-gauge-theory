import ChargeLimit.ScalarClock

/-! Splitting a scalar Euclidean semigroup into a damped clock
and a spatial character. The difference test rules out
discontinuous spatial phases on each surviving clock. -/
noncomputable section
open Paper Filter MeasureTheory Set Complex WeakDual
open scoped Topology InnerProductSpace SchwartzMap FourierTransform ContDiff
namespace ChargeLimit.Heat
open Spectral
namespace ScalarStep
variable {s t : ℝ}

variable {z : ℝ → Three → ℂ}

structure Sample (z : ℝ → Three → ℂ) : Prop where
  join : ∀ s t, 0 < s → 0 < t → ∀ a b, z (s+t) (a+b) = z s a * z t b
  star_eq : ∀ t, 0 < t → ∀ a, z t (-a) = star (z t a)
  norm : ∀ t, 0 < t → ∀ a, ‖z t a‖ ≤ 1
  diff : ∀ t, 0 < t → ∀ a, ‖a‖ ≤ t → ‖z t a - z t 0‖ ≤ ‖1 - z t 0‖

def timer (z : ℝ → Three → ℂ) (t : ℝ) := ‖z t 0‖
def level (z : ℝ → Three → ℂ) := -Real.log (timer z 1)
def ratio (z : ℝ → Three → ℂ) (a : Three) := z 1 a / (timer z 1:ℂ)

namespace Sample
variable (h : Sample z)
include h

lemma doubled (ht : 0 < t) (a : Three) : z (t+t) 0 = ((‖z t a‖ ^ 2 : ℝ) : ℂ) := by
  rw [← neg_add_cancel a,h.join t t ht ht,h.star_eq t ht,star_def,conj_mul',ofReal_pow]

lemma amplitude (ht : 0 < t) (a : Three) : ‖z t a‖ = timer z t := by
  have he := ofReal_injective ((h.doubled ht a).symm.trans (h.doubled ht 0))
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

lemma time (ht : 0 < t) : z t 0 = (timer z t : ℂ) := by
  unfold timer
  have he := h.doubled (half_pos ht) 0
  rw [add_halves] at he
  rw [he,norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]

lemma clock : Clock (timer z) := by
  refine ⟨?_,fun t ht => ⟨norm_nonneg _,h.norm t ht 0⟩⟩
  intro s t hs ht
  have he := h.join s t hs ht 0 0
  rw [add_zero] at he
  exact (congrArg (fun w : ℂ => ‖w‖) he).trans (norm_mul _ _)

lemma nonnegative : 0 ≤ level z :=
  neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) (h.norm 1 one_pos 0))

lemma silent (hz : timer z 1 = 0) (ht : 0 < t) (a : Three) : z t a = 0 := by
  by_contra he
  have hp : 0 < timer z t := (h.amplitude ht a) ▸ norm_pos_iff.mpr he
  exact (h.clock.positive ht hp one_pos).ne hz.symm

variable (hp : 0 < timer z 1)
include hp

lemma unit : ratio z 0 = 1 := by
  rw [ratio,h.time one_pos,div_self (ofReal_ne_zero.mpr hp.ne')]

lemma split (ht : 0 < t) (a : Three) : z t a = (timer z t : ℂ) * ratio z a := by
  rw [ratio,← mul_div_assoc,eq_div_iff (ofReal_ne_zero.mpr hp.ne'),← h.time ht,
    ← h.time one_pos,← h.join t 1 ht one_pos,← h.join t 1 ht one_pos,zero_add,add_zero]

lemma add (a b : Three) : ratio z (a+b) = ratio z a * ratio z b := by
  have e := h.join 1 1 one_pos one_pos a b
  rw [h.split hp (by positivity) _,h.split hp one_pos a,h.split hp one_pos b,
    h.clock.mul _ _ one_pos one_pos,ofReal_mul,mul_mul_mul_comm _ (ratio z a)] at e
  exact mul_left_cancel₀ (mul_ne_zero (ofReal_ne_zero.mpr hp.ne')
    (ofReal_ne_zero.mpr hp.ne')) e

lemma conjugate (a : Three) : ratio z a * star (ratio z a) = 1 := by
  have he : star (ratio z a) = ratio z (-a) := by
    rw [ratio,ratio,star_div₀,h.star_eq 1 one_pos,star_def,conj_ofReal]
  rw [he,← h.add hp,add_neg_cancel,h.unit hp]

lemma delay (ht : 0 < t) : timer z t = Real.exp (-(t * level z)) :=
  h.clock.exponential hp ht

lemma bound (ht : 0 < t) {a : Three} (ha : ‖a‖ ≤ t) :
    ‖ratio z a - 1‖ ≤ Real.exp (t * level z) - 1 := by
  have he := h.diff t ht a ha
  have hu := h.clock.positive one_pos hp ht
  rw [h.split hp ht a,h.time ht,← mul_sub_one,norm_mul,norm_real,Real.norm_eq_abs,
    abs_of_pos hu,← ofReal_one,← ofReal_sub,norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (h.clock.range t ht).2)] at he
  apply le_of_mul_le_mul_left _ hu
  rw [mul_sub,mul_one,h.delay hp ht,← Real.exp_add,neg_add_cancel,Real.exp_zero,
    ← h.delay hp ht]
  exact he

end Sample
end ScalarStep
end ChargeLimit.Heat
