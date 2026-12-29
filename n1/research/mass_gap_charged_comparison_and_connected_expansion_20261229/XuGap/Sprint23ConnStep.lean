import XuGap.Sprint23SeparatedInsertion
import XuGap.Sprint23SupportAlgebra

/-! One finite regular-gas contribution to Conn (2)-(3), with the original
two cover units on the rooted input. All entries here are post-Wick components.
No target connected, polarized or separated estimate is assumed. -/
noncomputable section
namespace XuGap.Sprint23
open Finset
variable {I J V O R : Type*} [DecidableEq V] [DecidableEq O] [NormedCommRing R]
variable {u v C : ℝ}

theorem half_reserve (hu : 0 ≤ u) (hv : 4*u*v ≤ 1) {k n : ℕ} (hc : (k:ℝ) ≤ v*n) :
    Real.exp ((n:ℝ)/2) * (1+2*u)^k ≤ Real.exp (n:ℝ) := by
  have hr : 1+2*u ≤ Real.exp (2*u) := by rw [add_comm]; exact Real.add_one_le_exp _
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr k)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  have h1 := mul_le_mul_of_nonneg_right hc (show 0 ≤ 2*u by positivity)
  have h2 := mul_le_mul_of_nonneg_right hv (show 0 ≤ (n:ℝ) by positivity)
  linarith

/-- The finite input roster and the actual shell counts used in Conn §3. -/
structure Cover (A : Finset I) (X : I → Finset V) (o : I → O) (n : I → ℕ)
    (v C : ℝ) : Prop where
  live : ∀ i ∈ A, (X i).Nonempty
  size : ∀ i ∈ A, ((X i).card:ℝ) ≤ v*n i
  count : ∀ x k, ((((hits X A x).filter fun i => n i = k).image o).card : ℝ) ≤ C*((k:ℝ)+1)^4

/-- Per-anchor bound, including all label choices and all previous weights
already in the coefficient norm. -/
def rooted (A : Finset I) (o : I → O) (n : I → ℕ) (a : I → R) (g : ℝ) :=
  ∀ y, (∑ i ∈ A with o i = y, ‖a i‖ * Real.exp (2*(n i:ℝ))) ≤ g

variable {X : I → Finset V} {A : Finset I} {o : I → O} {n : I → ℕ}

theorem tilted_from_root (hu : 0 ≤ u) (hv : 4*u*v ≤ 1) (hC : 0 ≤ C)
    (hc : Cover A X o n v C) {a : I → R} {g : ℝ} (hg : 0 ≤ g) (hr : rooted A o n a g)
    (x : V) :
    tilted X u (fun i => Real.exp ((n i:ℝ)/2)) a (hits X A x) ≤ 300*C*g := by
  refine le_trans ?_ (root_to_hit A X o n (fun i => ‖a i‖) (fun _ => norm_nonneg _)
    x hC hg hr (hc.count x))
  refine sum_le_sum fun i hi => ?_
  rw [mul_comm _ ‖a i‖, mul_assoc]
  exact mul_le_mul_of_nonneg_left (half_reserve hu hv (hc.size i (mem_filter.mp hi).1))
    (norm_nonneg _)

variable [NormedAlgebra ℝ R] [NormOneClass R] [CompleteSpace R]

/-- B is the set of left insertions assigned to one output anchor.
Allow all overlaps, including contact. r is distance to the right source
in units where a component spans at most half its cover number. -/
theorem conn_regular (hu : 0 < u) (hu' : u ≤ 1) (hv : 4*u*v ≤ 1)
    (hC : 0 ≤ C) (hc : Cover A X o n v C)
    (a q : I → R) {g₀ g₂ : ℝ} (h₀ : 0 ≤ g₀) (h₂ : 0 ≤ g₂)
    (ha : rooted A o n a g₀) (hq : rooted A o n q g₂) (hs : 300*C*g₀ ≤ u/16)
    (B : Finset J) (p : J → R) (Y : J → Finset V) (l : J → ℕ)
    (hy : ∀ j ∈ B, ((Y j).card:ℝ) ≤ v*l j)
    (r : V → ℝ) (s : ℝ)
    (hdiam : ∀ i ∈ A, ∀ x ∈ X i, ∀ y ∈ X i, r x - r y ≤ (n i:ℝ)/2)
    (hr : ∀ i ∈ A, q i ≠ 0 → ∀ x ∈ X i, r x ≤ (n i:ℝ)/2)
    (hl : ∀ j ∈ B, ∀ x ∈ Y j, s - (l j:ℝ)/2 ≤ r x) :
    IsUnit (gas X a A) ∧
    (∑ j ∈ B, ‖p j * covariance X a q A (Y j)‖) ≤
      (4800*C/u) * Real.exp (-s) * g₂ * ∑ j ∈ B, ‖p j‖ * Real.exp (l j:ℝ) := by
  have ht := fun x => (tilted_from_root hu.le hv hC hc h₀ ha x).trans hs
  have hq' := tilted_from_root hu.le hv hC hc h₂ hq
  have ha' (x : V) : budget X u a (hits X A x) ≤ u/8 := by
    refine (hit_budget A X o n a x hu.le (v := v) (by linarith) hc.size hC h₀ ha
      (hc.count x)).trans ?_
    linarith
  refine ⟨(regular_unit ∅ hu.le hu' hc.live a ha').1, ?_⟩
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have h := separated_insertion hu hu' hc.live r _ (by intro i; positivity) hdiam
    a q ht (show 0 ≤ 300*C*g₂ by positivity) hq' hr (Y j) _ (hl j hj)
  refine ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))).trans ?_
  rw [neg_sub, sub_eq_add_neg]
  calc
    _ = (4800*C/u)*Real.exp (-s)*g₂ * (‖p j‖ *
        (Real.exp ((l j:ℝ)/2) * (1+2*u)^(Y j).card)) := by rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (half_reserve hu.le hv (hy j hj)) (norm_nonneg _))
      (by positivity)

end XuGap.Sprint23
#print axioms XuGap.Sprint23.half_reserve
#print axioms XuGap.Sprint23.Cover
#print axioms XuGap.Sprint23.rooted
#print axioms XuGap.Sprint23.tilted_from_root
#print axioms XuGap.Sprint23.conn_regular
