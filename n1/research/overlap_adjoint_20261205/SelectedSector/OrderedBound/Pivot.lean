import OrderedBound.Read

/-! Deletion of the first source slot and corresponding matrix coordinate preserves the order of all other sources and all pair positions. -/
namespace XuGap.OrderedBound
noncomputable section
open scoped BigOperators

section
open ActualFiniteSU2OverlapU01 Matrix Equiv
open scoped Matrix Matrix.Norms.L2Operator
variable {N k r : ℕ} (h : k + r*2 = N)
    (A : Matrix (Fin (N+1)) (Fin (N+1)) ℂ) (f : Fin (k+1) → Fin (N+1) → ℂ)

include h in
theorem more : k+1+r*2 = N+1 := by omega

def rest (j : Fin k) (i : Fin N) := f j.succ i.succ

theorem first : blocks (more h) (.inl 0) = 0 :=
  Fin.ext (source_val _ _)

theorem next (i : Fin k) :
    blocks (more h) (.inl i.succ) = (blocks h (.inl i)).succ :=
  Fin.ext (by simp only [source_val,Fin.val_succ])

theorem later (j : Fin r) (t : Fin 2) :
    blocks (more h) (.inr (j,t)) = (blocks h (.inr (j,t))).succ :=
  Fin.ext (by rw [pair_val,Fin.val_succ,pair_val]; omega)

theorem cut_sources (π : Perm (Fin N)) :
    sources (more h) f (Perm.decomposeFin.symm (0,π)) =
      f 0 0 * sources h (rest f) π := by
  unfold sources
  rw [Fin.prod_univ_succ]
  simp only [first h,next h,Perm.decomposeFin_symm_apply_zero,Perm.decomposeFin_symm_apply_succ,
    swap_self,Equiv.refl_apply,rest]

theorem cut_pairs (π : Perm (Fin N)) :
    pairs (more h) A (Perm.decomposeFin.symm (0,π)) =
      pairs h (A.submatrix Fin.succ Fin.succ) π := by
  simp only [pairs,later h,Perm.decomposeFin_symm_apply_succ,swap_self,
    Equiv.refl_apply,submatrix_apply]

end

/-! When the first row is supported in the first coordinate, only permutations fixing that coordinate contribute. Their signs agree exactly with the smaller permutation signs. -/
section
open ActualFiniteSU2OverlapU01 Matrix Equiv
open scoped Matrix Matrix.Norms.L2Operator
variable {N k r : ℕ} (h : k + r*2 = N)
    (A : Matrix (Fin (N+1)) (Fin (N+1)) ℂ) (f : Fin (k+1) → Fin (N+1) → ℂ)

variable (hf : ∀ i, i ≠ 0 → f 0 i = 0)

include hf in
theorem pivot_sum : sum (more h) A f =
    f 0 0 * sum h (A.submatrix Fin.succ Fin.succ) (rest f) := by
  unfold sum
  rw [← Perm.decomposeFin.symm.sum_comp,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single 0]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [cut_sources h,cut_pairs h,Perm.decomposeFin.symm_sign,if_pos rfl,one_mul]
    ring
  · intro i _ hi
    refine Finset.sum_eq_zero fun π _ => ?_
    rw [sources,Fin.prod_univ_succ,first h,Perm.decomposeFin_symm_apply_zero,hf i hi,
      zero_mul,mul_zero,zero_mul]
  · simp

include hf h in
theorem pivot : orderedWord (N+1) (k+1) A f =
    f 0 0 * orderedWord N k (A.submatrix Fin.succ Fin.succ) (rest f) := by
  rw [read (more h),read h,pivot_sum h A f hf,mul_div_assoc]

end

end
end XuGap.OrderedBound
#print axioms XuGap.OrderedBound.more
#print axioms XuGap.OrderedBound.rest
#print axioms XuGap.OrderedBound.first
#print axioms XuGap.OrderedBound.next
#print axioms XuGap.OrderedBound.later
#print axioms XuGap.OrderedBound.cut_sources
#print axioms XuGap.OrderedBound.cut_pairs
#print axioms XuGap.OrderedBound.pivot_sum
#print axioms XuGap.OrderedBound.pivot
