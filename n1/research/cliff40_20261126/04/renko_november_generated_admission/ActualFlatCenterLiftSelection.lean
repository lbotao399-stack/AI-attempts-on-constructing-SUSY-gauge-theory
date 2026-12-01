import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace ActualFlatCenterLiftSelection

theorem connector_sign_add {G : Type*} [AddCommGroup G] (a b c : G) :
    a + (b-a) - (b-c) = c := by abel

theorem face_single_cross {G : Type*} [AddCommGroup G] (a : G) :
    a+0-a-0 = 0 := by abel

theorem local_potential_shift {G : Type*} [AddCommGroup G] (a b c : G) :
    (b-a)+(c-b)=c-a := by abel

theorem noise_same {G : Type*} [Group G] (s v q : G)
    (hc : ∀ x : G, s*x=x*s) :
    (s*v)*(s*q)⁻¹=v*q⁻¹ := by
  calc
    (s*v)*(s*q)⁻¹ = (s*(v*q⁻¹))*s⁻¹ := by simp [mul_inv_rev, mul_assoc]
    _ = ((v*q⁻¹)*s)*s⁻¹ := by rw [hc (v*q⁻¹)]
    _ = v*q⁻¹ := by simp [mul_assoc]

theorem healthy_not_opposite (a b t : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hat : a ≤ t) (hbt : b ≤ t)
    (ht : t ≤ 1) (hs : a^2+b^2=4) : False := by
  have h1 : a ≤ 1 := hat.trans ht
  have h2 : b ≤ 1 := hbt.trans ht
  have h3 := mul_nonneg ha (sub_nonneg.mpr h1)
  have h4 := mul_nonneg hb (sub_nonneg.mpr h2)
  nlinarith

theorem complex_chord_exclude (a b n : ℝ)
    (ha : a < 2) (hb : b < 2) (hn : 1 ≤ n)
    (hs : a+b=2*n+2) : False := by linarith

theorem normalize_character {R : Type*} [Field R] (s a b : R) :
    (s*a)/b=s*(a/b) := by rw [mul_div_assoc]

theorem fourier_odd_zero (a : ℝ) (h : a = -a) : a=0 := by linarith

theorem average_budget {ι : Type*} (S : Finset ι) (a : ι → ℝ) (C : ℝ)
    (hS : 0 < S.card) (h : ∀ i ∈ S, a i ≤ C) :
    (∑ i ∈ S, a i)/(S.card:ℝ) ≤ C := by
  apply (div_le_iff₀ (by exact_mod_cast hS)).mpr
  calc
    _ ≤ ∑ _i ∈ S, C := Finset.sum_le_sum h
    _ = _ := by simp [mul_comm]

#print axioms connector_sign_add
#print axioms face_single_cross
#print axioms local_potential_shift
#print axioms noise_same
#print axioms healthy_not_opposite
#print axioms complex_chord_exclude
#print axioms normalize_character
#print axioms fourier_odd_zero
#print axioms average_budget

end ActualFlatCenterLiftSelection
