import XuGap.EnergyBlocks
noncomputable section
open scoped BigOperators
namespace XuGap

theorem actualDifferenceKernel_row (j n : ℕ) :
    ∑ k ∈ Finset.range n, 1/(1+|(j:ℝ)-k|)^2 ≤ 4 := by
  let f (k : ℕ) : ℝ := 1/(1+(k:ℝ))^2
  let a := (Finset.range n).filter (fun k => k ≤ j)
  let b := (Finset.range n).filter (fun k => ¬k ≤ j)
  have ha : ∑ k ∈ a,1/(1+|(j:ℝ)-k|)^2 ≤ 2 := by
    calc
      _ = ∑ k ∈ a,f (j-k) := by
        apply Finset.sum_congr rfl
        intro k hk
        have h : k ≤ j := (Finset.mem_filter.1 hk).2
        rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
        simp [f,Nat.cast_sub h]
      _ = ∑ k ∈ a.image (fun k => j-k),f k := by
        symm
        apply Finset.sum_image
        intro k hk l hl h
        have h1 : k ≤ j := (Finset.mem_filter.1 hk).2
        have h2 : l ≤ j := (Finset.mem_filter.1 hl).2
        omega
      _ ≤ ∑ k ∈ Finset.range (j+1),f k := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk
          obtain ⟨i,_hi,rfl⟩ := Finset.mem_image.1 hk
          exact Finset.mem_range.2 (by omega)
        · intro k _ _
          unfold f
          positivity
      _ ≤ 2 := by simpa [f] using (band_series (C := 1) (by norm_num) (j+1))
  have hb : ∑ k ∈ b,1/(1+|(j:ℝ)-k|)^2 ≤ 2 := by
    calc
      _ = ∑ k ∈ b,f (k-j) := by
        apply Finset.sum_congr rfl
        intro k hk
        have h : j ≤ k := Nat.le_of_lt (Nat.lt_of_not_ge (Finset.mem_filter.1 hk).2)
        rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
        simp [f,Nat.cast_sub h]
      _ = ∑ k ∈ b.image (fun k => k-j),f k := by
        symm
        apply Finset.sum_image
        intro k hk l hl h
        have h1 : ¬k ≤ j := (Finset.mem_filter.1 hk).2
        have h2 : ¬l ≤ j := (Finset.mem_filter.1 hl).2
        omega
      _ ≤ ∑ k ∈ Finset.range n,f k := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk
          obtain ⟨i,hi,rfl⟩ := Finset.mem_image.1 hk
          have hi' := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
          exact Finset.mem_range.2 (by omega)
        · intro k _ _
          unfold f
          positivity
      _ ≤ 2 := by simpa [f] using (band_series (C := 1) (by norm_num) n)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun k => k ≤ j)]
  have h := add_le_add ha hb
  norm_num [a,b] at h ⊢
  exact h

theorem actualDifferenceKernel_col (k n : ℕ) :
    ∑ j ∈ Finset.range n, 1/(1+|(j:ℝ)-k|)^2 ≤ 4 := by
  simpa only [abs_sub_comm] using actualDifferenceKernel_row k n

theorem actualLinearBlock_normalize (j k : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    A*(1+(j:ℝ)+k)/(1+|(j:ℝ)-k|)^3 ≤
      (2*A*(1/(1+|(j:ℝ)-k|)^2))*(1+(k:ℝ)) := by
  have h : 1+(j:ℝ)+k ≤ 2*(1+(k:ℝ))*(1+|(j:ℝ)-k|) := by
    nlinarith [le_abs_self ((j:ℝ)-k),abs_nonneg ((j:ℝ)-k),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (abs_nonneg ((j:ℝ)-k))]
  have hp : 0 < 1+|(j:ℝ)-k| := by positivity
  apply (div_le_iff₀ (pow_pos hp 3)).2
  calc
    _ ≤ A*(2*(1+(k:ℝ))*(1+|(j:ℝ)-k|)) := mul_le_mul_of_nonneg_left h hA
    _ = _ := by field_simp; ring

#print axioms XuGap.actualDifferenceKernel_row
#print axioms XuGap.actualDifferenceKernel_col
#print axioms XuGap.actualLinearBlock_normalize
end XuGap
