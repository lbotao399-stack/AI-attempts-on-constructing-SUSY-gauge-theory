import ChargeLimit.MassTest
import ChargeLimit.MinorLetters

/-! Mixed rows with a variable price on each linear insertion.
The subtraction in a bilinear costs six even at positive comparison mass. -/
noncomputable section
open Paper Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ChargeLimit.MassBound
variable {n : Type} [Fintype n] [DecidableEq n] {N : ℕ+}
open Minor Contact ChargeLimit.Finite Ordered MeasureTheory Filter
open scoped Topology SchwartzMap
variable {β : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)} {k : ℕ}

def price (ρ : ℝ) : Paper.Field → ℝ
  | .bilinear _ => 6 * ρ^2 + 6
  | .strength i j _ => if i = j then 0 else ρ * (1/1000)

def row (ρ : ℝ) (Z : MatrixZ) (l : Paper.Field) := ∑ m, ‖Z l m‖ * price ρ m
def bill (ρ : ℝ) (Z : MatrixZ) (l : Fin k → Paper.Field) := ∏ i, row ρ Z (l i)

lemma bill_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (Z : MatrixZ) (l : Fin k → Paper.Field) :
    0 ≤ bill ρ Z l := by
  refine Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun m _ =>
    mul_nonneg (norm_nonneg _) ?_
  cases m with
  | bilinear => rw [price]; positivity
  | strength => rw [price]; split <;> positivity

lemma bill_one (Z : MatrixZ) (l : Fin k → Paper.Field) : bill 1 Z l = total Z l := by
  have he : price 1 = Minor.cost := by
    funext m
    cases m <;> norm_num [price,Minor.cost]
  simp only [bill,row,he,budget,total]

lemma row_id (ρ : ℝ) (l : Paper.Field) : row ρ 1 l = price ρ l := by
  rw [row,Finset.sum_eq_single l]
  · simp
  · intro m _ hm
    rw [Matrix.one_apply_ne (Ne.symm hm),norm_zero,zero_mul]
  exact fun hn => (hn (Finset.mem_univ _)).elim

lemma letter {ρ : ℝ} (hρ : 0 ≤ ρ) (hc : IsCutoff c) (hu : wilsonWeight β c U ≠ 0)
    (x : Lattice N) (m : Paper.Field) : Cover (latticeField x U m) (price ρ m) ρ := by
  cases m with
  | bilinear u => exact bilinear_priced _ _ _ _
  | strength i j α =>
    by_cases h : i = j
    · rw [price,if_pos h,h,lattice_diagonal]
      exact Cover.zero
    rw [price,if_neg h]
    exact strength_priced hρ hc hu _ _ _ _

theorem words {ρ : ℝ} (hρ : 0 ≤ ρ) (hc : IsCutoff c) (hu : wilsonWeight β c U ≠ 0)
    (Z : MatrixZ) (l : Fin k → Paper.Field) (x : Fin k → Lattice N) :
    Cover (letters Z l x U) (bill ρ Z l) ρ :=
  Cover.prod fun i => Cover.sum fun m => (letter hρ hc hu (x i) m).smul (Z (l i) m)

end ChargeLimit.MassBound
