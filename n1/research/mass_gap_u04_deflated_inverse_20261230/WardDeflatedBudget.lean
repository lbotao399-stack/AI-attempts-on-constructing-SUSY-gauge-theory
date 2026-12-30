import XuGap.WardDeflatedGrowth

/-!
# At most k units of deletion leave one unit on every larger set
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

variable {I : Type*} [Fintype I] [DecidableEq I] (x : I → ℝ)

def Fits (z : I → ℝ) (k : ℕ) :=
  (∀ i, 0 ≤ z i) ∧ (∀ i, z i ≤ 1) ∧ ∑ i, z i ≤ (k:ℝ)

omit [DecidableEq I] in
theorem remaining_ge {z : I → ℝ} {k : ℕ} (hx : ∀ i, 0 ≤ x i) (hz : Fits z k) :
    1 ≤ remaining x z :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
    mul_nonneg (hx i) (sub_nonneg.mpr (hz.2.1 i)))

omit [DecidableEq I] in
theorem residue_ge {z : I → ℝ} {k : ℕ} (hz : Fits z k)
    (u : Finset I) (hu : k < u.card) : 1 ≤ ∑ i ∈ u, (1-z i) := by
  have h₁ := (Finset.sum_le_sum_of_subset_of_nonneg
    (f := z) (Finset.subset_univ u) (fun i _ _ => hz.1 i)).trans hz.2.2
  have h₂ : (k:ℝ)+1 ≤ u.card := by exact_mod_cast hu
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]
  linarith

omit [DecidableEq I] in
theorem cover_layer {z : I → ℝ} {k : ℕ} (hx : ∀ i, 0 ≤ x i) (hz : Fits z k)
    (u : Finset I) :
    action (k+1) u (item x u) ≤ action k u (item x u) +
      action (k+1) u (item x u * ∑ i ∈ u, (1-z i)) := by
  have h0 : 0 ≤ item x u := item_nn x hx u
  have hm := mul_nonneg h0
    (Finset.sum_nonneg (s := u) fun i _ => sub_nonneg.mpr (hz.2.1 i))
  by_cases h : u.card ≤ k
  · have h' : u.card ≤ k+1 := by omega
    simp only [action,if_pos h,if_pos h']
    exact le_add_of_nonneg_right hm
  by_cases g : u.card ≤ k+1
  · simp only [action,if_neg h,if_pos g,zero_add]
    exact le_mul_of_one_le_right h0 (residue_ge hz u (Nat.lt_of_not_ge h))
  simp [action,h,g]

#print axioms XuGap.WardDeflated.Fits
#print axioms XuGap.WardDeflated.remaining_ge
#print axioms XuGap.WardDeflated.residue_ge
#print axioms XuGap.WardDeflated.cover_layer

end XuGap.WardDeflated
