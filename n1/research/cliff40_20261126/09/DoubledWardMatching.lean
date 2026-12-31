import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace DoubledWardMatching
open scoped BigOperators

/-- The four block products of the doubled auxiliary inverse, using
the same ordered noncommutative multiplication as the actual matrices. -/
theorem doubled_left_inverse {R : Type*} [Ring R] (D G N : R)
    (hN : (1+G*D)*N=1) :
    D*(N*G) - (D*N*G-1)=1 ∧ D*N-D*N=0 ∧
    N*G+G*(D*N*G-1)=0 ∧ N+G*(D*N)=1 := by
  have h : N+G*D*N=1 := by
    rw [add_mul, one_mul] at hN
    exact hN
  refine ⟨?_, sub_self _, ?_, ?_⟩
  · noncomm_ring
  · calc
      _ = (N+G*D*N-1)*G := by noncomm_ring
      _ = 0 := by rw [h, sub_self, zero_mul]
  · rw [← mul_assoc]
    exact h

/-- The auxiliary-source completion gives the same ordered effective
inverse as direct modified fermion precision. -/
theorem contact_identity {R : Type*} [Ring R] (D G N : R)
    (hN : (1+G*D)*N=1) : G-G*D*N*G=N*G := by
  have h : N+G*D*N=1 := by
    rw [add_mul, one_mul] at hN
    exact hN
  calc
    _ = G - (N+G*D*N)*G + N*G := by noncomm_ring
    _ = N*G := by rw [h, one_mul, sub_self, zero_add]

/-- Choice of a single owned word leaves a spare input proof radius. -/
theorem one_port_reserve (S H : ℝ) (n : ℕ)
    (hS : 0 ≤ S) (hSH : S ≤ H) (hH : 0 < H) :
    S^n ≤ H^(n+1)/H := by
  rw [pow_succ, mul_div_cancel_right₀ _ hH.ne']
  exact pow_le_pow_left₀ hS hSH n

/-- A port and its complete word support connect both endpoint supports. -/
theorem port_word_overlap {X : Type*} [DecidableEq X]
    (Y Z E : Finset X) (i j : X)
    (hi : i∈Y) (hie : i∈E) (hj : j∈Z) (hje : j∈E) :
    (Y∩E).Nonempty ∧ ((Y∪E)∩Z).Nonempty := by
  exact ⟨⟨i, Finset.mem_inter.mpr ⟨hi,hie⟩⟩,
         ⟨j, Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hje,hj⟩⟩⟩

/-- Summing a selected owner word using uniform residual port incidence
costs the rooted edge bill, not a sum of all positions. -/
theorem rooted_owner_charge {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (edge incid : ι → ℝ) (Γ B H : ℝ)
    (hH : 0 < H) (hΓ : 0 ≤ Γ)
    (he : ∀ i ∈ I, 0 ≤ edge i)
    (hi : ∀ i ∈ I, incid i ≤ Γ/H)
    (hB : ∑ i ∈ I, edge i ≤ B) :
    (∑ i ∈ I, edge i * incid i) ≤ Γ*B/H := by
  calc
    _ ≤ ∑ i ∈ I, edge i * (Γ/H) :=
      Finset.sum_le_sum fun i hi' => mul_le_mul_of_nonneg_left (hi i hi') (he i hi')
    _ = (∑ i ∈ I, edge i) * (Γ/H) := by rw [Finset.sum_mul]
    _ ≤ B*(Γ/H) := mul_le_mul_of_nonneg_right hB (div_nonneg hΓ hH.le)
    _ = Γ*B/H := by ring

theorem complete_rooted_charge (a b Γ B H : ℝ) (_hH : 0 < H)
    (ha : a≤Γ) (hb : b≤Γ*B/H) :
    a+b≤Γ*(1+B/H) := by
  calc
    _ ≤ Γ+Γ*B/H := add_le_add ha hb
    _ = _ := by ring

/-- Each supported positive odd-degree reference monomial is
square-zero, so its exact exponential has no nonlinear tail. -/
theorem squarezero_tail {R : Type*} [MonoidWithZero R] (z : R)
    (hz : z*z=0) (n : ℕ) : z^(n+2)=0 := by
  rw [pow_add, pow_two, hz, mul_zero]

#print axioms squarezero_tail
#print axioms doubled_left_inverse
#print axioms contact_identity
#print axioms one_port_reserve
#print axioms port_word_overlap
#print axioms rooted_owner_charge
#print axioms complete_rooted_charge
end DoubledWardMatching
