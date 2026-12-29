import XuGap.Sprint23RootedPolarization
import Mathlib.Data.Finset.Lattice.Fold

/-! Conn (1) to the hit norm used at a nonlinear step. The possible
anchors may change completely from one cover size to the next. -/
noncomputable section
namespace XuGap.Sprint23
open Finset

def reserve (n : ℕ) : ℝ :=
  2*(n:ℝ)^4 + 16*(n:ℝ)^3 + 72*(n:ℝ)^2 + 208*n + 300

theorem cover_sum (N : ℕ) :
    ∑ n ∈ range N, ((n:ℝ)+1)^4 * Real.exp (-(n:ℝ)) ≤ 300 := by
  let f := fun n : ℕ => reserve n * Real.exp (-(n:ℝ))
  have h (n : ℕ) : ((n:ℝ)+1)^4 * Real.exp (-(n:ℝ)) ≤ f n - f (n+1) := by
    have hr : reserve n = ((n:ℝ)+1)^4 + reserve (n+1) / 2 := by
      unfold reserve
      push_cast
      ring
    have hhalf : Real.exp (-1) ≤ 1/2 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
    have h' : f (n+1) ≤ reserve (n+1)/2 * Real.exp (-(n:ℝ)) := by
      unfold f
      rw [Nat.cast_add_one, neg_add, Real.exp_add, mul_comm (Real.exp _), ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hhalf (by unfold reserve; positivity)
    have eq : f n = (((n:ℝ)+1)^4 + reserve (n+1)/2) * Real.exp (-(n:ℝ)) :=
      congrArg (fun t => t * Real.exp (-(n:ℝ))) hr
    rw [eq, add_mul]
    linarith
  refine (sum_le_sum (s := range N) (fun n _ => h n)).trans ?_
  rw [sum_range_sub']
  have h0 : f 0 = 300 := by norm_num [f, reserve]
  rw [h0]
  exact sub_le_self _ (by unfold f reserve; positivity)

variable {I V O : Type*} [DecidableEq V] [DecidableEq O]

/-- C can include the four-dimensional block factor. Only the number of
distinct roots on each shell is required, without a common maximizer. -/
theorem root_to_hit (A : Finset I) (X : I → Finset V) (o : I → O) (n : I → ℕ)
    (c : I → ℝ) (hc : ∀ i, 0 ≤ c i) (x : V) {C g : ℝ} (hC : 0 ≤ C) (hg : 0 ≤ g)
    (hr : ∀ y, (∑ i ∈ A with o i = y, c i * Real.exp (2*(n i:ℝ))) ≤ g)
    (hgeom : ∀ k : ℕ, ((((hits X A x).filter fun i => n i = k).image o).card : ℝ) ≤
      C * ((k:ℝ)+1)^4) :
    ∑ i ∈ hits X A x, c i * Real.exp (n i:ℝ) ≤ 300 * C * g := by
  let H := hits X A x
  let F := fun i => c i * Real.exp (n i:ℝ)
  let N := H.sup n + 1
  have hm : ∀ i ∈ H, n i ∈ range N :=
    fun _ hi => mem_range.mpr (Nat.lt_succ_of_le (le_sup hi))
  change ∑ i ∈ H, F i ≤ _
  rw [← sum_fiberwise_of_maps_to hm F]
  have hs (k : ℕ) :
      (∑ i ∈ H with n i = k, F i) ≤ ((k:ℝ)+1)^4 * Real.exp (-(k:ℝ)) * (C*g) := by
    let B := H.filter fun i => n i = k
    have hb (y : O) : (∑ i ∈ B with o i = y, F i) ≤ g * Real.exp (-(k:ℝ)) := by
      have sub : (B.filter fun i => o i = y) ⊆ A.filter fun i => o i = y := by
        intro i hi
        obtain ⟨hi, hy⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hi).1).1, hy⟩
      have b : (∑ i ∈ B with o i = y, c i * Real.exp (2*(n i:ℝ))) ≤ g :=
        (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ =>
          mul_nonneg (hc i) (Real.exp_pos _).le)).trans (hr y)
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right b (Real.exp_pos _).le)
      rw [sum_mul]
      refine sum_congr rfl fun i hi => ?_
      have hk : n i = k := (mem_filter.mp (mem_filter.mp hi).1).2
      unfold F
      rw [hk, mul_assoc, ← Real.exp_add, show 2*(k:ℝ) + -(k:ℝ) = k by ring]
    change ∑ i ∈ B, F i ≤ _
    rw [← sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem o hi : ∀ i ∈ B, o i ∈ B.image o) F]
    refine (sum_le_sum (fun y _ => hb y)).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (hgeom k) (by positivity :
      0 ≤ g * Real.exp (-(k:ℝ)))).trans_eq (by ring)
  refine (sum_le_sum (fun k _ => hs k)).trans ?_
  rw [← sum_mul, mul_assoc 300]
  exact mul_le_mul_of_nonneg_right (cover_sum N) (mul_nonneg hC hg)

variable {R : Type*} [NormedCommRing R]

omit [DecidableEq V] in
theorem cover_weight {u v : ℝ} (hu : 0 ≤ u) (hv : 2*u*v ≤ 1) {D : Finset V} {n : ℕ}
    (hc : (D.card:ℝ) ≤ v*n) : (1+2*u)^D.card ≤ Real.exp (n:ℝ) := by
  have hr : 1+2*u ≤ Real.exp (2*u) := by rw [add_comm]; exact Real.add_one_le_exp _
  refine (pow_le_pow_left₀ (by positivity) hr D.card).trans ?_
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ v*n*(2*u) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = 2*u*v*n := by ring
    _ ≤ 1*(n:ℝ) := mul_le_mul_of_nonneg_right hv (by positivity)
    _ = _ := one_mul _

theorem hit_budget (A : Finset I) (X : I → Finset V) (o : I → O) (n : I → ℕ)
    (a : I → R) (x : V) {u v C g : ℝ} (hu : 0 ≤ u) (hv : 2*u*v ≤ 1)
    (hc : ∀ i ∈ A, ((X i).card:ℝ) ≤ v*n i) (hC : 0 ≤ C) (hg : 0 ≤ g)
    (hr : ∀ y, (∑ i ∈ A with o i = y, ‖a i‖ * Real.exp (2*(n i:ℝ))) ≤ g)
    (hgeom : ∀ k : ℕ, ((((hits X A x).filter fun i => n i = k).image o).card : ℝ) ≤
      C * ((k:ℝ)+1)^4) :
    budget X u a (hits X A x) ≤ 300 * C * g := by
  refine le_trans ?_ (root_to_hit A X o n (fun i => ‖a i‖) (fun _ => norm_nonneg _)
    x hC hg hr hgeom)
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (cover_weight hu hv (hc i (mem_filter.mp hi).1)) (norm_nonneg _)

end XuGap.Sprint23
#print axioms XuGap.Sprint23.reserve
#print axioms XuGap.Sprint23.cover_sum
#print axioms XuGap.Sprint23.root_to_hit
#print axioms XuGap.Sprint23.cover_weight
#print axioms XuGap.Sprint23.hit_budget
