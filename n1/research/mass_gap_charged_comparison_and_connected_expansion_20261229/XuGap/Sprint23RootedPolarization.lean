import XuGap.Sprint23MixedResponse
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List

/-! Factorial-free estimates for the polarized regular gas at a fixed root.
The assembled finite difference itself has a factorial; only the polarized
coefficient, or the explicitly divided rooted derivative, cancels it. -/
noncomputable section
namespace XuGap.Sprint23
open Finset
variable {I V R : Type*} [DecidableEq V] [NormedCommRing R]
variable {u : ℝ} {X : I → Finset V} {A : Finset I}

theorem radius_factor (hu : 0 < u) (n : ℕ) (hn : 0 < n) :
    (2 / (u / (16*(n:ℝ))))^n / n.factorial ≤ (32 * Real.exp 1 / u)^n := by
  have h : (n:ℝ)^n / n.factorial ≤ (Real.exp 1)^n := by
    rw [← Real.exp_nat_mul, mul_one]
    exact Real.pow_div_factorial_le_exp n (by positivity) n
  calc
    _ = (32/u)^n * ((n:ℝ)^n/n.factorial) := by
      rw [show 2 / (u / (16*(n:ℝ))) = (32/u)*(n:ℝ) by field_simp; ring,
        mul_pow, mul_div_assoc]
    _ ≤ (32/u)^n * (Real.exp 1)^n := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [← mul_pow]; congr 1; ring

variable [NormedAlgebra ℝ R] [NormOneClass R] [HasSummableGeomSeries R]

theorem polarized (D : Finset V) (hu : 0 < u) (hu' : u ≤ 1)
    (hx : ∀ i ∈ A, (X i).Nonempty) (d : (I → R) → ℝ) (ps : List (I → R))
    (hs : ∀ q ∈ ps, fresh q ∧ 0 ≤ d q ∧ ∀ x, budget X u q (hits X A x) ≤ d q)
    (a : I → R) (ha : ∀ x, budget X u a (hits X A x) ≤ u/16) :
    ‖mixed X A D ps a‖ / ps.length.factorial ≤
      (32 * Real.exp 1 / u)^ps.length * (ps.map d).prod * (1+u)^D.card := by
  by_cases hn : ps.length = 0
  · have hp := List.length_eq_zero_iff.mp hn
    subst ps
    simpa [mixed] using (regular_unit D hu.le hu' hx a (fun x => (ha x).trans (by linarith))).2
  have hn' := Nat.pos_of_ne_zero hn
  have hn'' : (0:ℝ) < ps.length := by exact_mod_cast hn'
  let r := u / (16*(ps.length:ℝ))
  have hr : 0 < r := by unfold r; positivity
  have hr' : ps.length*r = u/16 := by unfold r; field_simp; ring
  have h := mixed_budget D hu.le hu' hx hr d ps hs a (by
    intro x
    rw [hr']
    linarith [ha x])
  have hd : 0 ≤ (ps.map d).prod := by
    apply List.prod_nonneg
    intro z hz
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
    exact (hs q hq).2.1
  refine (div_le_div_of_nonneg_right h (by positivity)).trans ?_
  rw [mul_div_right_comm, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (radius_factor hu _ hn') hd) (by positivity)

/-- Absolute sum over a roster of distinguished occurrences, for example
all those assigned to one root. The supports may coincide or intersect. -/
theorem rooted_polarized {J : Type*} (B : Finset J) (Y : J → Finset V) (p : J → R)
    (hu : 0 < u) (hu' : u ≤ 1) (hx : ∀ i ∈ A, (X i).Nonempty)
    (d : (I → R) → ℝ) (ps : List (I → R))
    (hs : ∀ q ∈ ps, fresh q ∧ 0 ≤ d q ∧ ∀ x, budget X u q (hits X A x) ≤ d q)
    (a : I → R) (ha : ∀ x, budget X u a (hits X A x) ≤ u/16) :
    (∑ j ∈ B, ‖p j * mixed X A (Y j) ps a‖ / ps.length.factorial) ≤
      (32 * Real.exp 1 / u)^ps.length * (ps.map d).prod *
        ∑ j ∈ B, ‖p j‖ * (1+u)^(Y j).card := by
  rw [mul_sum]
  refine sum_le_sum fun j _ => (div_le_div_of_nonneg_right (norm_mul_le _ _) (by positivity)).trans ?_
  rw [mul_div_assoc, mul_left_comm _ ‖p j‖]
  exact mul_le_mul_of_nonneg_left (polarized (Y j) hu hu' hx d ps hs a ha) (norm_nonneg _)

/- The resummed change with at least one further marked occurrence. The
second direction here need not be square-zero. The radius difference
vanishes identically on the empty support. -/
omit [NormedAlgebra ℝ R] in
theorem rooted_remainder {J : Type*} (B : Finset J) (Y : J → Finset V) (p : J → R)
    (hu : 0 < u) (hu' : u ≤ 1) (hx : ∀ i ∈ A, (X i).Nonempty)
    (a q : I → R) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ u/16)
    (ha : ∀ x, budget X u a (hits X A x) ≤ u/16)
    (hq : ∀ x, budget X u q (hits X A x) ≤ d) :
    (∑ j ∈ B, ‖p j * (avoid X (a+q) A (Y j) - avoid X a A (Y j))‖) ≤
      (8*d/u) * ∑ j ∈ B, ‖p j‖ * ((1+2*u)^(Y j).card - (1+u)^(Y j).card) := by
  have hb (x : V) : budget X u (a+q) (hits X A x) ≤ u/8 :=
    (budget_add _ _ hu.le _ _).trans ((add_le_add (ha x) (hq x)).trans (by linarith))
  have h := connected_exclusion hu.le hu' (show 0 ≤ 8*d/u by positivity) hx hb
    (fun x => (ha x).trans (by linarith)) (by
      intro x
      rw [add_sub_cancel_left, div_mul_cancel₀ _ hu.ne', show 8*d/8=d by ring]
      exact hq x)
  rw [mul_sum]
  refine sum_le_sum fun j _ => (norm_mul_le _ _).trans ?_
  rw [mul_left_comm _ ‖p j‖]
  exact mul_le_mul_of_nonneg_left (h.2.2 (Y j)).2.2 (norm_nonneg _)

end XuGap.Sprint23
#print axioms XuGap.Sprint23.radius_factor
#print axioms XuGap.Sprint23.polarized
#print axioms XuGap.Sprint23.rooted_polarized
#print axioms XuGap.Sprint23.rooted_remainder
