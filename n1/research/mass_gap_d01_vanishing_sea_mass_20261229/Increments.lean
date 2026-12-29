import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.SeaMass
set_option maxHeartbeats 1000000


/-!
Uniform bound on nonlinear mass increments on a complete interval.
A radius smallness assumption is imposed only on the global terminal
envelope. Nothing here bounds the exponential of the scalar over all sites.
-/

variable {p L C h G : ℝ}

lemma usable_hit (hp : 0 ≤ p) (hh : 0 ≤ h) (hsmall : 16*p*h ≤ 1/2)
    (hG : G ≤ 16*p*h^2) :
    G ≤ h ∧ p*(h+G) ≤ 1/2 := by
  have hg : G ≤ h := by
    nlinarith [mul_le_mul_of_nonneg_right hsmall hh]
  exact ⟨hg, by nlinarith [mul_le_mul_of_nonneg_left hg hp]⟩

lemma nonlinear_step (hL : 1 ≤ L) (_hC : 0 ≤ C) (hp : 0 ≤ p)
    (hm : C ≤ L/2) (hh : 0 ≤ h) (hsmall : 16*p*h ≤ 1/2)
    (hg : 0 ≤ G) (hG : G ≤ 16*p*h^2) :
    C*L*G + 2*p*(h+G)^2 ≤ 16*p*(L*h)^2 := by
  have hn := (usable_hit hp hh hsmall hG).1
  have hls : 1 ≤ L^2 := by nlinarith
  have he : (h+G)^2 ≤ (2*h)^2 := by nlinarith
  have hL0 : 0 ≤ L := by linarith
  calc
    _ ≤ (L/2)*L*(16*p*h^2) + 2*p*(2*h)^2 := by
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left he (by positivity))
      exact mul_le_mul (mul_le_mul_of_nonneg_right hm hL0) hG hg (by positivity)
    _ = 8*p*(L*h)^2 + 8*p*h^2 := by ring
    _ ≤ 16*p*(L*h)^2 := by
      nlinarith [mul_le_mul_of_nonneg_right hls (show 0 ≤ 8*p*h^2 by positivity)]

theorem mass_recurrence (n : ℕ) (a r : ℕ → ℝ) (hL : 1 ≤ L) (hC : 0 ≤ C)
    (hp : 0 ≤ p) (hm : C ≤ L/2) (ha : ∀ i, 0 ≤ a i)
    (hf : ∀ i, a (i+1) = L * a i) (hb : 16*p*a n ≤ 1/2)
    (hr : ∀ i, 0 ≤ r i) (hz : r 0 = 0)
    (hs : ∀ i < n, p*(a i + r i) ≤ 1/2 →
      r (i+1) ≤ C*L*r i + 2*p*(a i+r i)^2) :
    ∀ i ≤ n, r i ≤ 16*p*(a i)^2 := by
  have ha' : Monotone a := monotone_nat_of_le_succ fun i ↦ by
    rw [hf i]
    exact le_mul_of_one_le_left (ha i) hL
  intro i hi
  induction i with
  | zero =>
    rw [hz]
    positivity
  | succ i ih =>
    have hlt : i < n := hi
    have hsmall : 16*p*a i ≤ 1/2 :=
      (mul_le_mul_of_nonneg_left (ha' hlt.le) (by positivity : 0 ≤ 16*p)).trans hb
    have hg := ih hlt.le
    rw [hf i]
    exact (hs i hlt (usable_hit hp (ha i) hsmall hg).2).trans
      (nonlinear_step hL hC hp hm (ha i) hsmall (hr i) hg)

theorem signed_decay (A B f g : ℕ → ℝ) (p M : ℝ)
    (hM : 0 ≤ M) (hp : 0 ≤ p) (h0 : f 0 ≤ M * A 0) (h1 : g 0 ≤ M * B 0)
    (hf : ∀ i, f (i+1) ≤ p * f i + M * (A (i+1) - p * A i))
    (hg : ∀ i, g (i+1) ≤ p * g i + (f i)^2)
    (hn : ∀ i, 0 ≤ f i)
    (hb : ∀ i, p * B i + M * (A i)^2 ≤ B (i+1)) :
    ∀ i, f i ≤ M * A i ∧ g i ≤ M * B i := by
  intro i
  induction i with
  | zero => exact ⟨h0, h1⟩
  | succ i ih =>
    constructor
    · nlinarith [hf i, mul_le_mul_of_nonneg_left ih.1 hp]
    · have hu := pow_le_pow_left₀ (hn i) ih.1 2
      nlinarith [hg i, mul_le_mul_of_nonneg_left ih.2 hp, mul_le_mul_of_nonneg_left (hb i) hM]

#print axioms Overlap.SeaMass.usable_hit
#print axioms Overlap.SeaMass.nonlinear_step
#print axioms Overlap.SeaMass.mass_recurrence
#print axioms Overlap.SeaMass.signed_decay

end Overlap.SeaMass
