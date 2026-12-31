import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace NovemberIntrinsicCloverRealMerit

theorem split_exponent {R : Type*} [CommRing R] (t a c : R) :
    c*a + c*(t-a) + (1-c)*t = t := by ring

theorem collision {R : Type*} [Ring R] (d b : R) :
    (1+d)*(1+b) = 1+(d+b+d*b) := by simp [add_mul, mul_add, add_assoc, add_comm, add_left_comm]

theorem collision_bound {d b s p : ℝ} (hs : 0 ≤ s) (_hp : 0 ≤ p)
    (hd : |d| ≤ s) (hb : 0 ≤ b) (hb' : b ≤ p) :
    |d| + b + |d| * b ≤ s+(1+s)*p := by
  have h1 := mul_le_mul_of_nonneg_right hd hb
  have h2 := mul_le_mul_of_nonneg_left hb' hs
  nlinarith

theorem warm_cut {t d : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ d)
    (h : d ≤ t/2) : d^5 ≤ t^5 := by
  have hdt : d ≤ t := by linarith
  exact pow_le_pow_left₀ hd hdt 5

theorem cold_witness {α : Type*} (d b : α → Prop) (h : ∀ z, d z → b z)
    (z : α) (hd : d z) : b z := h z hd

theorem union_event {R : Type*} [Ring R] {d b : R}
    (h : d+b+d*b ≠ 0) : d ≠ 0 ∨ b ≠ 0 := by
  by_cases hd : d = 0
  · right
    intro hb
    apply h
    simp [hd, hb]
  · exact Or.inl hd

theorem selected_owner_event {α ι : Type*} [DecidableEq ι]
    (S : Finset ι) (old cold event : ι → α → Prop) (z : α)
    (hold : ∀ i ∈ S, old i z → event i z)
    (hcold : ∀ i ∈ S, cold i z → event i z)
    (h : ∀ i ∈ S, old i z ∨ cold i z) :
    ∀ i ∈ S, event i z := by
  intro i hi
  exact (h i hi).elim (hold i hi) (hcold i hi)

#print axioms split_exponent
#print axioms collision
#print axioms collision_bound
#print axioms warm_cut
#print axioms cold_witness
#print axioms union_event
#print axioms selected_owner_event

end NovemberIntrinsicCloverRealMerit
