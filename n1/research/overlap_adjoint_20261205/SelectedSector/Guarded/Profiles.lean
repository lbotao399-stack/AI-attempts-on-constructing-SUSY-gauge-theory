import ConnectedGas.Selected

/-! The ordered telescoping identity of November §11.1(5) on the complete physical input list. Positions, including repeats, keep their original order. -/
namespace XuGap.Guarded
noncomputable section
open scoped BigOperators

variable {n : ℕ} (f : Fin n → ℝ)

def share (i : Fin n) := (1 - f i) * ∏ j : Fin n with j < i, f j

theorem telescope : ∑ i, share f i = 1 - ∏ i, f i := by
  have e := Finset.prod_one_sub_ordered Finset.univ (fun i => 1 - f i)
  simp only [sub_sub_cancel] at e
  unfold share
  rw [e,sub_sub_cancel]

theorem share_nonneg (h : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) (i : Fin n) :
    0 ≤ share f i :=
  mul_nonneg (sub_nonneg.mpr (h i).2) (Finset.prod_nonneg fun j _ => (h j).1)

theorem share_zero (i : Fin n) (h : f i = 1) : share f i = 0 := by
  rw [share,h,sub_self,zero_mul]

theorem prod_unit (h : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) :
    (∏ i, f i) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Finset.prod_nonneg fun i _ => (h i).1,
    Finset.prod_le_one (fun i _ => (h i).1) fun i _ => (h i).2⟩

theorem small_plateau (g : Fin n → ℝ) (overlap : ∀ i, f i ≠ 0 → g i = 1) :
    (∏ i, f i) * (1 - ∏ i, g i) = 0 := by
  by_cases e : ∏ i, f i = 0
  · rw [e,zero_mul]
  have one : (∏ i, g i) = 1 := Finset.prod_eq_one fun i hi =>
    overlap i (fun z => e (Finset.prod_eq_zero hi z))
  rw [one,sub_self,mul_zero]

end
end XuGap.Guarded
#print axioms XuGap.Guarded.share
#print axioms XuGap.Guarded.telescope
#print axioms XuGap.Guarded.share_nonneg
#print axioms XuGap.Guarded.share_zero
#print axioms XuGap.Guarded.prod_unit
#print axioms XuGap.Guarded.small_plateau
