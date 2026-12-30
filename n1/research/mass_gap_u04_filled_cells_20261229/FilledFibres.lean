import XuGap.FilledBasic

/-!
# Two elementary ways to sum rooted estimates

The index type itself can be infinite. All the estimates hold
for any finite family retained in the expansion.
-/

noncomputable section
open Real
namespace XuGap.Filled

variable {ι J : Type}

theorem sum_fibres [DecidableEq J] (s : Finset ι) (u : ι → J) (f : ι → ℝ)
    (b : J → ℝ) (h : ∀ j ∈ s.image u, ∑ i ∈ s with u i = j, f i ≤ b j) :
    ∑ i ∈ s, f i ≤ ∑ j ∈ s.image u, b j := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := s) (t := s.image u) (g := u)
    (fun i hi => Finset.mem_image_of_mem u hi) f]
  exact Finset.sum_le_sum h

theorem fibres_const [DecidableEq J] (s : Finset ι) (u : ι → J) (f : ι → ℝ)
    {c A : ℝ} (hc : 0 ≤ c) (ha : ((s.image u).card : ℝ) ≤ A)
    (h : ∀ j ∈ s.image u, ∑ i ∈ s with u i = j, f i ≤ c) :
    ∑ i ∈ s, f i ≤ A * c := by
  refine (sum_fibres s u f (fun _ => c) h).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ha hc

/-- The four spatial powers are paid out of a single unit of cover.
This constant has no dependence on the size of the lattice. -/
def shell : ℝ := (8:ℝ)^4 * (1 - exp (-(1/2)))⁻¹

theorem shell_pos : 0 < shell := by
  have h : 0 < 1 - exp (-(1/2)) := sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))
  unfold shell
  positivity

theorem sum_shells (s : Finset ι) (u : ι → ℕ) (f : ι → ℝ)
    {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ n ∈ s.image u,
      ∑ i ∈ s with u i = n, f i ≤ b * ((1 + (n:ℝ)) ^ 4 * exp (-(n : ℝ)))) :
    ∑ i ∈ s, f i ≤ b * shell := by
  calc
    _ ≤ ∑ n ∈ s.image u, b * ((1 + (n:ℝ)) ^ 4 * exp (-(n : ℝ))) :=
      sum_fibres s u f _ h
    _ ≤ ∑ n ∈ s.image u, b * (8 ^ 4 * exp (-(1/2) * (n:ℝ))) :=
      Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (shell_cost (Nat.cast_nonneg n)) hb
    _ ≤ _ := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (finite_decay _ (by norm_num : (0:ℝ) < 1/2)) (by positivity)) hb

#print axioms XuGap.Filled.sum_fibres
#print axioms XuGap.Filled.fibres_const
#print axioms XuGap.Filled.shell
#print axioms XuGap.Filled.shell_pos
#print axioms XuGap.Filled.sum_shells

end XuGap.Filled
