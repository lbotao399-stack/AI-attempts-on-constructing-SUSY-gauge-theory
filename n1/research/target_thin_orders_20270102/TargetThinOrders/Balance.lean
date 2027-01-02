import TargetThinOrders.Shape

/-! A single radius balances a finite family of adjacent ratios. No positive floor is required. -/

namespace TargetThinOrders
noncomputable section
open Finset Filter
open scoped Topology
variable {c : ℕ → ℝ} {t A : ℝ} {k : ℕ}
def Balance (c : ℕ → ℝ) (s : Finset ℕ) (t : ℝ) : Prop :=
  0 ≤ t ∧ t ≤ 1 ∧
  (t < 1 → ∀ i ∈ s, c i ≤ 2 * c (i+2)*t^2) ∧
  (0 < t → ∃ i ∈ s, 0 < c i ∧ 2 * c (i+2)*t^2 ≤ c i)

theorem choose_one (c : ℕ → ℝ) (i : ℕ) :
    ∃ t, Balance c {i} t := by
  by_cases hi : c i ≤ 0
  · refine ⟨0,le_rfl,zero_le_one,?_,by simp⟩
    simpa using hi
  have p := lt_of_not_ge hi
  by_cases hle : 2 * c (i+2) ≤ c i
  · refine ⟨1,zero_le_one,le_rfl,by simp,fun _ => ⟨i,by simp,p,?_⟩⟩
    simpa using hle
  have d : 0 < 2 * c (i+2) := p.trans (lt_of_not_ge hle)
  let x := c i / (2 * c (i+2))
  have hx : 0 < x := div_pos p d
  have hl : x < 1 := (div_lt_one d).mpr (lt_of_not_ge hle)
  have e : 2 * c (i+2) * (Real.sqrt x)^2 = c i := by
    rw [Real.sq_sqrt hx.le]
    exact mul_div_cancel₀ _ d.ne'
  refine ⟨Real.sqrt x,Real.sqrt_nonneg _,?_,?_,fun _ => ⟨i,by simp,p,e.le⟩⟩
  · simpa using Real.sqrt_le_sqrt hl.le
  · intro _ j hj
    obtain rfl := Finset.mem_singleton.mp hj
    exact e.ge

theorem Shape.balance_union (h : Shape c) {s r : Finset ℕ} {a b : ℝ}
    (x : Balance c s a) (y : Balance c r b) : Balance c (s ∪ r) (max a b) := by
  obtain ⟨ax,ay,au,al⟩ := x
  obtain ⟨bx,by',bu,bl⟩ := y
  refine ⟨ax.trans (le_max_left _ _), max_le ay by', ?_, ?_⟩
  · intro hi i hi'
    rcases mem_union.mp hi' with hx|hy
    · exact (au (le_max_left _ _ |>.trans_lt hi) i hx).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ax (le_max_left _ _) _)
          (mul_nonneg (by norm_num) (h.nn _)))
    · exact (bu (le_max_right _ _ |>.trans_lt hi) i hy).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bx (le_max_right _ _) _)
          (mul_nonneg (by norm_num) (h.nn _)))
  · rcases le_total b a with ba|ab
    · rw [max_eq_left ba]
      intro hp
      obtain ⟨i,hi,e,f⟩ := al hp
      exact ⟨i,mem_union_left _ hi,e,f⟩
    · rw [max_eq_right ab]
      intro hp
      obtain ⟨i,hi,e,f⟩ := bl hp
      exact ⟨i,mem_union_right _ hi,e,f⟩

theorem Shape.balance (h : Shape c) (s : Finset ℕ) : ∃ t, Balance c s t := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,le_rfl,zero_le_one,by simp,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨b,x⟩ := ih
    obtain ⟨r,y⟩ := choose_one c a
    exact ⟨max r b, by simpa using h.balance_union y x⟩

end
end TargetThinOrders

#print axioms TargetThinOrders.Balance
#print axioms TargetThinOrders.choose_one
#print axioms TargetThinOrders.Shape.balance_union
#print axioms TargetThinOrders.Shape.balance
