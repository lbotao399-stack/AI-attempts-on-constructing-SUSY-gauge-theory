import SeedAffected.Restriction

/-! For affected rows the actual signed defect is bounded by the two absolute Gram products and the identity row. -/
namespace XuGap.SeedAffected
noncomputable section
open scoped BigOperators

open ActualSixPhysicalRows851
open scoped Matrix
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {A : Matrix I J ℝ} {B : Matrix K J ℝ} {s t u v : ℝ}

theorem gram_row (h : Bounds (fun i j => |A i j|) s t) (j : J) :
    ∑ k, |(Aᵀ*A) j k| ≤ t*s := by
  have g : Bounds (fun j i => |A i j|) t s :=
    ⟨h.nonneg,h.pos,fun _ _ => abs_nonneg _,h.column,h.row⟩
  refine le_trans ?_ ((compose g h).row j)
  apply Finset.sum_le_sum
  intro k _
  rw [Matrix.mul_apply]
  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [chain,abs_mul])

theorem sub_sum (x y : J → ℝ) :
    ∑ j, |x j-y j| ≤ (∑ j, |x j|) + ∑ j, |y j| := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => by simpa using abs_sub_le (x j) 0 (y j)

theorem defect_row [DecidableEq J] (h : Bounds (fun i j => |A i j|) s t)
    (g : Bounds (fun i j => |B i j|) u v) (j : J) :
    ∑ k, |((1 : Matrix J J ℝ)-Aᵀ*A-Bᵀ*B) j k| ≤ 1+t*s+v*u := by
  have e : ∑ k, |(1 : Matrix J J ℝ) j k| ≤ 1 := by
    simp [Matrix.one_apply,abs_ite]
  refine (sub_sum (((1 : Matrix J J ℝ)-Aᵀ*A) j) ((Bᵀ*B) j)).trans (add_le_add ?_ (gram_row g j))
  exact (sub_sum ((1 : Matrix J J ℝ) j) ((Aᵀ*A) j)).trans (add_le_add e (gram_row h j))

end
end XuGap.SeedAffected
#print axioms XuGap.SeedAffected.gram_row
#print axioms XuGap.SeedAffected.sub_sum
#print axioms XuGap.SeedAffected.defect_row
