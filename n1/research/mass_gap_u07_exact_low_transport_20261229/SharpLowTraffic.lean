import XuGap.SharpLowRoute
import Mathlib.Tactic.Ring

/-!
# An estimate using the total weighted number of visits to each edge
-/

noncomputable section
namespace XuGap.SharpLow

variable {K J E : Type*} [Fintype K] [Fintype J] [DecidableEq J]
    [NormedAddCommGroup E]

structure Route (J E : Type*) where
  length : ℕ
  edge : Fin length → J
  increment : Fin length → E

variable (p : K → ℝ) (a : K → Route J E) (d : J → ℝ)
    (v z : K → E) (η : K → ℝ) (L C : ℝ)

def Route.count (r : Route J E) := visits r.edge

def Route.total (r : Route J E) := ∑ i, r.increment i

def traffic (j : J) : ℝ := ∑ i, p i * (a i).count j

omit [NormedAddCommGroup E] [Fintype J] in
theorem traffic_eq (j : J) : traffic p a j = ∑ i, p i * visits (a i).edge j := rfl

omit [NormedAddCommGroup E] in
theorem weighted (hC : ∀ j, traffic p a j ≤ C) (hd : ∀ j, 0 ≤ d j) :
    (∑ i, p i * ∑ j, (a i).count j * d j) ≤ C * ∑ j, d j := by
  simp_rw [Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hC j) (hd j)

theorem traversal (hp : ∀ i, 0 ≤ p i) (hL : 0 ≤ L) (hd : ∀ j, 0 ≤ d j)
    (hC : ∀ j, traffic p a j ≤ C)
    (hs : ∀ i, p i ≠ 0 → ((a i).length : ℝ) ≤ L)
    (hu : ∀ i, p i ≠ 0 → ∀ k, ‖(a i).increment k‖^2 ≤ d ((a i).edge k))
    (he : ∀ i, p i ≠ 0 → ‖v i - z i - (a i).total‖^2 ≤ η i) :
    (∑ i, p i * ‖v i - z i‖^2) ≤
      2 * L * (C * ∑ j, d j) + 2 * ∑ i, p i * η i := by
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (weighted p a d C hC hd) (by positivity)) le_rfl)
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : p i = 0
  · simp [hi]
  · have h := direct_cost (a i).edge d (a i).increment (hu i hi)
      (v i) (z i) (η i) L (he i hi) (hs i hi)
    refine (mul_le_mul_of_nonneg_left h (hp i)).trans_eq ?_
    unfold Route.count
    ring

#print axioms XuGap.SharpLow.Route
#print axioms XuGap.SharpLow.Route.count
#print axioms XuGap.SharpLow.Route.total
#print axioms XuGap.SharpLow.traffic
#print axioms XuGap.SharpLow.traffic_eq
#print axioms XuGap.SharpLow.weighted
#print axioms XuGap.SharpLow.traversal

end XuGap.SharpLow
