import TargetThinPolynomials.Smeared
import TargetThinPolynomials.Parities

/-! Total variation of the original site and parity weights. Both parities together pay for one winding lattice. -/

namespace TargetThinPolynomials
noncomputable section
open Paper Matrix MeasureTheory TargetReconstruction TargetGenerationWords TargetThinVolume
open scoped Matrix.Norms.L2Operator ComplexOrder SchwartzMap
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m n : ℕ} {c : SU2 → ℝ} {β : ℝ}

open TargetThinGluino
open TargetThinNull TargetThinAnnihilator
theorem totalWeight_le (hd : 0 < p m) (n : ℕ) (e : X.R × Test) :
    totalWeight (weight X m n) e ≤ ((p m / K m n)^4 + 80) * sizeFive e.2 := by
  have h := Real.tsum_le_of_sum_le (f := cell (N := K m n) (p m) e.2)
    (fun j => cell_nonneg _ _ j) (sum_cell hd e.2)
  rw [(cell_summable hd e.2).tsum_prod, tsum_fintype] at h
  rw [totalWeight, Fintype.sum_prod_type]
  exact (Finset.sum_le_sum fun x _ => tile_pair hd e.2 x).trans h

def testCost {V : Type} (w : Word V) : ℝ :=
  (w.map fun e => 81 * sizeFive e.2).prod

theorem load_nonneg (X : RawArray p K Z) (m n : ℕ) (w : Word X.R) :
    0 ≤ loadWord X m n w := by
  induction w with
  | nil => simp [loadWord]
  | cons e w ih =>
    rw [loadWord, List.map_cons, List.prod_cons]
    exact mul_nonneg (totalWeight_nn _ _) ih

theorem testCost_nonneg {V : Type} (w : Word V) : 0 ≤ testCost w := by
  induction w with
  | nil => simp [testCost]
  | cons e w ih =>
    rw [testCost, List.map_cons, List.prod_cons]
    exact mul_nonneg (mul_nonneg (by norm_num) (sizeFive_nonneg _)) ih

theorem load_le (hd : 0 < p m) (ha : p m / K m n ≤ 1) (w : Word X.R) :
    loadWord X m n w ≤ testCost w := by
  induction w with
  | nil => simp [loadWord, testCost]
  | cons e w ih =>
    rw [loadWord, testCost, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    refine mul_le_mul ((totalWeight_le hd n e).trans ?_) ih
      (load_nonneg X m n w) (mul_nonneg (by norm_num) (sizeFive_nonneg _))
    exact mul_le_mul_of_nonneg_right
      (by linarith only [pow_le_one₀ (show 0 ≤ p m / K m n by positivity) ha (n := 4)])
      (sizeFive_nonneg _)

end
end TargetThinPolynomials

#print axioms TargetThinPolynomials.totalWeight_le
#print axioms TargetThinPolynomials.testCost
#print axioms TargetThinPolynomials.load_nonneg
#print axioms TargetThinPolynomials.testCost_nonneg
#print axioms TargetThinPolynomials.load_le
