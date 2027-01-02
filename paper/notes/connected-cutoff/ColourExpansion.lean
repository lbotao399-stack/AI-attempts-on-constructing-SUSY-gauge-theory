import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn

/-! # Ordered colour choices and repeated pairs -/
namespace Paper.Occupied

/-- Each position makes its own choice. Multiplication keeps the list order. -/
theorem colour_expansion {R ι α : Type*} [Semiring R] [Fintype α] {j : ℕ}
    (v : Fin j → ι) (X : ι × α → R) :
    (List.ofFn fun i => ∑ a : α, X (v i,a)).prod =
      ∑ c : Fin j → α, (List.ofFn fun i => X (v i,c i)).prod := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.ofFn_succ,List.prod_cons,ih (fun i => v i.succ),Finset.sum_mul]
    rw [← (Fin.consEquiv (fun _ : Fin (j+1) => α)).sum_comp,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [List.ofFn_succ,Fin.consEquiv]

/-- Only the given pairs need to commute, even in a noncommutative semiring. -/
theorem repeated_pair_zero {R ι : Type*} [Semiring R] (X : ι → R)
    (hc : ∀ i t, X i * X t = X t * X i) (hz : ∀ i, X i * X i = 0)
    (w : List ι) (h : ¬ w.Nodup) : (w.map X).prod = 0 := by
  have kill (i : ι) (l : List ι) (hi : i ∈ l) : X i * (l.map X).prod = 0 := by
    induction l with
    | nil => simp at hi
    | cons t l ih =>
      rw [List.map_cons,List.prod_cons,← mul_assoc]
      rcases List.mem_cons.mp hi with rfl | hit
      · rw [hz,zero_mul]
      · rw [hc,mul_assoc,ih hit,mul_zero]
  induction w with
  | nil => exact (h List.nodup_nil).elim
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons]
    by_cases hi : i ∈ l
    · exact kill i l hi
    · rw [ih (fun hl => h (List.nodup_cons.mpr ⟨hi,hl⟩)),mul_zero]

end Paper.Occupied
