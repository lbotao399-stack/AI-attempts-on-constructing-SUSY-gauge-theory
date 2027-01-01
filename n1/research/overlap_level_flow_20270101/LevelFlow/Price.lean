import LevelFlow.Cost

/-! The local column error controls each complete profile row, with every multinomial factor retained. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
namespace LevelFlow

variable {V : ℕ → Type} [∀ n, NormedAddCommGroup (V n)] [∀ n, NormedSpace ℂ (V n)]
  {X : Type} [AddCommGroup X] [Module ℂ X]
variable {T : Tests X V} {B : Family V X} {s : ℕ}
variable {b : ℕ → ℂ} {H : ∀ n, Module.End ℂ (V n)} {ε C : ℝ}
variable {ι : Type} [Fintype ι] {d : ℕ}

open scoped Classical

theorem Five.position (p : Five T B b H ε s) (a : d ≤ s)
    (x : Rows V ι d) (i j : Index ι d) :
    ‖b (field j) • edge T B i j (x j) - (if j = i then H (field i) (x i) else 0)‖ ≤
      fee i j * (ε * ‖x‖) := by
  have u := mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) p.nonneg
  by_cases e : j = i
  · subst j
    rw [if_pos rfl,pivot,fee,if_pos (self_lower i),tsub_self,count_zero,norm_one,one_mul]
    exact (p.leading _ (pos i) ((small i).trans a) (x i)).trans u
  have e : j ≠ i := e
  rw [if_neg e,sub_zero,fee]
  by_cases k : LevelFlow.lower i j
  · rw [if_pos k,below T B e.symm k,smul_comm,norm_smul]
    exact mul_le_mul_of_nonneg_left
      ((p.lower _ (pos j) ((small j).trans a) (x j) (residual k e.symm)).trans u) (norm_nonneg _)
  · rw [if_neg k,outside T B k,LinearMap.zero_apply,smul_zero,norm_zero,zero_mul]

theorem Five.whole_row (p : Five T B b H ε s) (a : d ≤ s)
    (x : Rows V ι d) (i : Index ι d) :
    ‖stripped T B b ι d x i - H (field i) (x i)‖ ≤ price i * (ε * ‖x‖) := by
  have e : (∑ j : Index ι d, if j = i then H (field i) (x i) else 0) =
      H (field i) (x i) := by simp
  rw [stripped_row,← e,← Finset.sum_sub_distrib,price,Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => p.position a x i j))

end LevelFlow

#print axioms LevelFlow.Five.position
#print axioms LevelFlow.Five.whole_row
