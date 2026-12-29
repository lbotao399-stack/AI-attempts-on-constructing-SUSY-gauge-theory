import XuGap.Sprint05PrimitiveMinor

/-! Derive augmented cut parity from occurrence multiplicities before
choosing any residual permutation. The two external slots stay distinct. -/
open Finset Equiv

namespace XuGap.Sprint05

variable {V W I : Type} [DecidableEq V] [Fintype I]

def incidences (u v : W → V) (F : Finset W) (a b : V) (x y : I → V) (A : Finset V) :=
  (∑ e ∈ F, (hit A (u e) + hit A (v e))) + hit A a + hit A b +
    ∑ j, (hit A (x j) + hit A (y j))

theorem hit_sum (A : Finset V) (x : V) : ∑ z ∈ A, hit {z} x = hit A x := by
  simp [hit, eq_comm]

theorem degree_sum (u v : W → V) (F : Finset W) (a b : V) (x y : I → V) (A : Finset V) :
    ∑ z ∈ A, incidences u v F a b x y {z} = incidences u v F a b x y A := by
  have hh {J : Type} (s : Finset J) (f g : J → V) :
      (∑ z ∈ A, ∑ j ∈ s, (hit {z} (f j) + hit {z} (g j))) =
        ∑ j ∈ s, (hit A (f j) + hit A (g j)) := by
    rw [sum_comm]
    simp only [sum_add_distrib, hit_sum]
  unfold incidences
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, hh, hit_sum, hit_sum, hh]

theorem cut_degree (u v : W → V) (F : Finset W) (A : Finset V)
    (c : V → Bool) (hc : ∀ z, z ∈ A ↔ c z = true) :
    (∑ e ∈ F, (hit A (u e) + hit A (v e))) =
      (boundary u v F c).card + 2 * (inside u v F A).card := by
  rw [degree_identity]
  congr 1
  unfold boundary
  rw [card_eq_sum_ones, sum_filter]
  refine sum_congr rfl fun e _ => ?_
  simp only [split, hit, hc]
  cases c (u e) <;> cases c (v e) <;> simp

theorem slot_parity [Fintype V] (u v : W → V) (F : Finset W) (a b : V)
    (x y : I → V) (hd : ∀ z, ∃ d, incidences u v F a b x y {z} = 2 * d)
    (σ : Perm I) (c : V → Bool) : augmentedCount u v F a b x y σ c % 2 = 0 := by
  let A := univ.filter fun z => c z = true
  have hc (z : V) : z ∈ A ↔ c z = true := by simp [A]
  choose d hd' using hd
  have hsum : incidences u v F a b x y A = 2 * ∑ z ∈ A, d z := by
    rw [← degree_sum]
    simp only [hd', mul_sum]
  have hs : (∑ j, (hit A (x j) + hit A (y j))) =
      ∑ j, (hit A (x (σ j)) + hit A (y j)) := by
    rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp σ (fun i => hit A (x i))]
  have hab : hit A a + hit A b = (if c a = c b then 0 else 1) +
      2 * (if c a = true ∧ c b = true then 1 else 0) := by
    simp only [hit, hc]
    cases c a <;> cases c b <;> simp
  unfold incidences at hsum
  rw [hs, cut_degree u v F A c hc, cut_degree (fun j => x (σ j)) y univ A c hc] at hsum
  unfold boundary at hsum
  dsimp only at hsum
  unfold augmentedCount boundary
  omega

end XuGap.Sprint05

#print axioms XuGap.Sprint05.hit_sum
#print axioms XuGap.Sprint05.degree_sum
#print axioms XuGap.Sprint05.cut_degree
#print axioms XuGap.Sprint05.slot_parity
