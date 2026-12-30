import RetainedPaths.CoverPrice

/-! Sum all short levels, all stored open paths and all partner/path choices at an individual occurrence. The two long tails use the first-power row bounds. -/
namespace XuGap.RetainedPaths
noncomputable section
open scoped BigOperators
open SignedRows
open GroupedPaths
variable {Ω Y : Type} {n : ℕ} {α : ℝ}
    (A : Paths Ω α (Fin n) Y) (C : Paths Ω α (Fin n) (Fin n)) (k : ℕ)
variable {i : Fin n} {b s h χ ε : ℝ}

def slotBudget (k : ℕ) (s b h χ B : ℝ) :=
  (1-Real.exp (-(1:ℝ)/4))⁻¹ * (Real.exp χ * (Real.sqrt (1+b^2)*(1+h*s))) +
  Real.exp (2*χ-((k+1:ℕ):ℝ)/2)*(B+h*s)

theorem geometric (k : ℕ) :
    (∑ r : Fin (k+1), (Real.exp (-(1:ℝ)/4))^r.val) ≤
      (1-Real.exp (-(1:ℝ)/4))⁻¹ := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (Real.exp (-(1:ℝ)/4))^i)]
  have g := hasSum_geometric_of_lt_one (Real.exp_pos (-(1:ℝ)/4)).le
    (Real.exp_lt_one_iff.mpr (by norm_num))
  rw [← g.tsum_eq]
  exact g.summable.sum_le_tsum _ (fun i _ => pow_nonneg (Real.exp_pos _).le i)

theorem one_slot [Fintype Y] {B : ℝ} (ha : 0 ≤ α) (hh : 0 ≤ h) (hs : 0 ≤ s)
    (o : A.cap s) (p : C.cap B) (b χ : ℝ) (i : Fin n) :
    Summable (charge A C k (i := i) s b h χ) ∧
    (∑' l : label A C k i, charge A C k s b h χ l) ≤ slotBudget k s b h χ B := by
  have u := long_row A i ha χ (k+1) o
  have v := long_row C i ha χ (k+1) p
  let w := Real.exp χ * (Real.sqrt (1+b^2)*(1+h*s))
  have t : HasSum (charge A C k (i := i) s b h χ)
      ((∑ r : Fin (k+1), Real.exp (-(1:ℝ)/4)^r.val)*w +
        (h*(∑' p, longRow A i χ (k+1) p) + ∑' p, longRow C i χ (k+1) p)) := by
    apply HasSum.sum
    · simp only [Function.comp_def, short_price]
      exact (hasSum_fintype (fun r : Fin (k+1) => Real.exp (-(1:ℝ)/4)^r.val)).mul_right w
    · apply HasSum.sum
      · simp only [Function.comp_def,open_price]
        exact u.1.hasSum.mul_left h
      · simp only [Function.comp_def,send_price]
        exact v.1.hasSum
  refine ⟨t.summable,?_⟩
  rw [t.tsum_eq,slotBudget]
  refine add_le_add (mul_le_mul_of_nonneg_right (geometric k) (show 0 ≤ w by unfold w; positivity)) ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left u.2 hh) v.2).trans ?_
  exact le_of_eq (by ring)

end
end XuGap.RetainedPaths
#print axioms XuGap.RetainedPaths.slotBudget
#print axioms XuGap.RetainedPaths.geometric
#print axioms XuGap.RetainedPaths.one_slot
