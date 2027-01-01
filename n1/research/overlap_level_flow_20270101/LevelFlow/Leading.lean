import LevelFlow.Equation

/-! Two independent filtrations. Combined order can be preserved by a proper mixing term, whereas fixed field weight has no mixing. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
namespace LevelFlow

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
  {X : Type} [AddCommGroup X] [Module ℂ X]

variable (T : Tests X V) (B : Family V X) {s : ℕ}
variable {ι : Type} [Fintype ι] {d : ℕ}

def Supported (n : ℕ) (x : Rows V ι d) : Prop := ∀ i, n < total i → x i = 0

theorem filtered {x : Rows V ι d} {n : ℕ} (h : Supported n x) (z : ℂ) :
    Supported n (step T B z ι d x) := by
  intro i a
  rw [row]
  apply Finset.sum_eq_zero
  intro j _
  by_cases k : lower i j
  · rw [h j (a.trans_le (total_le k)),map_zero,smul_zero]
  · rw [outside T B k,LinearMap.zero_apply,smul_zero]

theorem at_field {x : Rows V ι d} {i : Index ι d} (h : Before priority (priority i) x)
    (z : ℂ) :
    step T B z ι d x i = z ^ order (jet i) • mainBlock T B (field i) (x i) := by
  rw [row,Finset.sum_eq_single i,pivot]
  · intro j _ e
    by_cases k : lower i j
    · rw [h j (earlier k e.symm),map_zero,smul_zero]
    · rw [outside T B k,LinearMap.zero_apply,smul_zero]
  · simp

theorem reflected {x : Rows V ι d} {n : ℕ} (h : T.works B s) (a : d ≤ s)
    {z : ℂ} (u : z ≠ 0) (k : Supported n (step T B z ι d x)) : Supported n x := by
  have b : ∀ r : ℕ, ∀ i : Index ι d, priority i < r → n < total i → x i = 0 := by
    intro r
    induction r with
    | zero => intro i e; omega
    | succ r ih =>
      intro i e l
      have t := k i l
      rw [row,Finset.sum_eq_single i,pivot] at t
      · have v := (smul_eq_zero.mp t).resolve_left (pow_ne_zero _ u)
        exact (main_regular T B h (pos i) ((small i).trans a)).1 (v.trans (map_zero _).symm)
      · intro j _ f
        by_cases q : lower i j
        · rw [ih j ((earlier q f.symm).trans_le (Nat.le_of_lt_succ e))
            (l.trans_le (total_le q)),map_zero,smul_zero]
        · rw [outside T B q,LinearMap.zero_apply,smul_zero]
      · simp
  exact fun i => b _ i (Nat.lt_succ_self _)

end LevelFlow

#print axioms LevelFlow.filtered
#print axioms LevelFlow.at_field
#print axioms LevelFlow.reflected
