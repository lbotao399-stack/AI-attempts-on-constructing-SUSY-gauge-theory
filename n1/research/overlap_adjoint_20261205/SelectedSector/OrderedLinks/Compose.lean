import OrderedLinks.Pullback
import ColumnWeights.Compression

/-! Absorb the factorial in the derivative rate. The value price and the positive-order coupling gain are unchanged by composition. -/
namespace XuGap.OrderedLinks
noncomputable section
open scoped BigOperators

open HeldChart (speed)
open WindowJets (marked)
open WickJets (priced)
open Filter Topology
open scoped ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {N : ℕ} {t D A B P : ℝ} {φ : E → F} {f : F → ℝ} {g : E → ℝ}
    (hd : 0 ≤ D) (ha : 0 ≤ A) (v : speed N 0 1 A φ) (z : φ 0 = 0)

def rate (N : ℕ) (D A : ℝ) : ℝ := (N.factorial:ℝ)*(1+D)*A

theorem rate_nn (N : ℕ) (hd : 0 ≤ D) (ha : 0 ≤ A) : 0 ≤ rate N D A := by
  unfold rate
  positivity

include hd ha v z in
theorem compose (p : priced N 0 D P f) :
    priced N 0 (rate N D A) P (f ∘ φ) := by
  refine ⟨p.1.comp v.1, fun j hj => ?_⟩
  by_cases e : j = 0
  · rw [e,norm_iteratedFDeriv_zero,Function.comp_apply,z,pow_zero,one_mul]
    exact WindowJets.cost p
  have hp := (norm_nonneg _).trans (WindowJets.cost p)
  have top : (j : WithTop ℕ∞) ≤ N := by exact_mod_cast hj
  have d : 1 ≤ 1+D := le_add_of_nonneg_right hd
  have h (i : ℕ) (hi : i ≤ j) : ‖iteratedFDeriv ℝ i f (φ 0)‖ ≤ (1+D)^j * P := by
    rw [z]
    exact (p.2 i (hi.trans hj)).trans (mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ hd (le_add_of_nonneg_left zero_le_one) _).trans
        (pow_le_pow_right₀ d hi)) hp)
  have a (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ j) : ‖iteratedFDeriv ℝ i φ 0‖ ≤ A^i :=
    (v.2 i lo (hi.trans hj)).trans_eq (one_mul _)
  have b : (1:ℝ) ≤ N.factorial := by exact_mod_cast Nat.factorial_pos N
  have c : (j.factorial:ℝ) ≤ (N.factorial:ℝ)^j :=
    (Nat.cast_le.mpr (Nat.factorial_le hj)).trans (le_self_pow₀ b e)
  refine (norm_iteratedFDeriv_comp_le p.1 v.1 top 0 h a).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c (by positivity))
    (pow_nonneg ha _)).trans_eq ?_
  rw [rate,mul_pow,mul_pow]
  ring

include hd ha v z in
theorem compose_marked (ht : 0 ≤ t) (p : marked N 0 t D P f) :
    marked N 0 t (rate N D A) P (f ∘ φ) := by
  have q := compose hd ha v z p.plain
  refine ⟨q,fun j lo hi => ?_⟩
  have b := (compose hd ha v z (WindowJets.centered p ht)).2 j hi
  have top : (j : WithTop ℕ∞) ≤ N := by exact_mod_cast hi
  rw [show (fun y => f 0 - f y) ∘ φ = (fun _ => f 0) - (f ∘ φ) from rfl,
    iteratedFDeriv_sub contDiff_const (q.1.of_le top),Pi.sub_apply,
    iteratedFDeriv_const_of_ne (by omega : j ≠ 0),Pi.zero_apply,zero_sub,norm_neg] at b
  exact b

end
end XuGap.OrderedLinks
#print axioms XuGap.OrderedLinks.rate
#print axioms XuGap.OrderedLinks.rate_nn
#print axioms XuGap.OrderedLinks.compose
#print axioms XuGap.OrderedLinks.compose_marked
