import TargetUniformOrder.Carrier

/-! Finite distributivity in slot order, including the empty product. No commutativity of the factors. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

theorem expand_slots {ι A : Type} [Fintype ι] [Semiring A] {k : ℕ}
    (f : Fin k → ι → A) :
    (List.ofFn fun i => ∑ x, f i x).prod =
      ∑ x : Fin k → ι, (List.ofFn fun i => f i (x i)).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (k+1) => ι)).sum_comp
      (fun x => (List.ofFn fun i => f i (x i)).prod),Fintype.sum_prod_type]
    rw [List.ofFn_succ,List.prod_cons,ih (fun i => f i.succ),Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [List.ofFn_succ,List.prod_cons,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]

theorem scalar_slots {A : Type} [Semiring A] [Algebra ℂ A] {k : ℕ}
    (c : Fin k → ℂ) (f : Fin k → A) :
    (List.ofFn fun i => c i • f i).prod =
      (∏ i, c i) • (List.ofFn f).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ,List.ofFn_succ,List.prod_cons,List.ofFn_succ (f := f),
      List.prod_cons,ih (fun i => c i.succ) (fun i => f i.succ)]
    rw [smul_mul_assoc,mul_smul_comm,smul_smul]

end
end TargetReconstruction.UniformOrder
