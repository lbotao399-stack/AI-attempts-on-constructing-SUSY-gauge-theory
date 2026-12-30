import XuGap.WardDeflatedOneStep

/-!
# Use the initial intervals to test every function of the degree
-/

noncomputable section
open scoped BigOperators
namespace XuGap.WardDeflated

variable {I J : Type*} [Fintype I] [Fintype J]

def cutSum (d : I → ℕ) (x : I → ℝ) (q : ℕ) := ∑ i, if d i ≤ q then x i else 0

theorem cut_step (d : I → ℕ) (x : I → ℝ) (f : ℕ → ℝ) (q : ℕ) :
    cutSum d (fun i => x i * f (d i)) (q+1) =
      cutSum d (fun i => x i * f (d i)) q +
        (cutSum d x (q+1) - cutSum d x q) * f (q+1) := by
  simp only [cutSum,← Finset.sum_sub_distrib,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : d i ≤ q
  · simp [h,Nat.le_succ_of_le h]
  by_cases h' : d i ≤ q+1
  · have he : d i = q+1 := by omega
    simp [h,h',he]
  simp [h,h']

theorem cut_base (d : I → ℕ) (x : I → ℝ) (f : ℕ → ℝ) :
    cutSum d (fun i => x i * f (d i)) 0 = cutSum d x 0 * f 0 := by
  simp only [cutSum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : d i ≤ 0
  · simp [Nat.eq_zero_of_le_zero h]
  simp only [if_neg h,zero_mul]

theorem distribution (d : I → ℕ) (e : J → ℕ) (x : I → ℝ) (y : J → ℝ)
    (h : ∀ q, cutSum d x q = cutSum e y q) (f : ℕ → ℝ)
    {n : ℕ} (hd : ∀ i, d i ≤ n) (he : ∀ j, e j ≤ n) :
    ∑ i, x i * f (d i) = ∑ j, y j * f (e j) := by
  have aux (q : ℕ) : cutSum d (fun i => x i * f (d i)) q =
      cutSum e (fun j => y j * f (e j)) q := by
    induction q with
    | zero => rw [cut_base,cut_base,h]
    | succ q ih => rw [cut_step,cut_step,ih,h,h]
  simpa only [cutSum,if_pos (hd _),if_pos (he _)] using aux n

#print axioms XuGap.WardDeflated.cutSum
#print axioms XuGap.WardDeflated.cut_step
#print axioms XuGap.WardDeflated.cut_base
#print axioms XuGap.WardDeflated.distribution

end XuGap.WardDeflated
