import ChargeLimit.MinorBilinear
import ChargeLimit.MinorStrength

/-! A product over mixed rows works in every order. There is no
separation, grading or index restriction on the labels or support. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Minor
open Contact
variable {N : ℕ+}
open ChargeLimit.Finite Ordered MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology SchwartzMap
variable {β : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)} {k : ℕ}

def cost : Paper.Field → ℝ
  | .bilinear _ => 12
  | .strength i j _ => if i = j then 0 else 1/1000

def budget (Z : MatrixZ) (l : Paper.Field) := ∑ m, ‖Z l m‖ * cost m

def total (Z : MatrixZ) (l : Fin k → Paper.Field) := ∏ i, budget Z (l i)

lemma cost_nonneg (m : Paper.Field) : 0 ≤ cost m := by
  cases m with
  | bilinear => norm_num [cost]
  | strength => rw [cost]; split <;> norm_num

lemma budget_nonneg (Z : MatrixZ) (l : Paper.Field) : 0 ≤ budget Z l :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (cost_nonneg _)

lemma total_nonneg (Z : MatrixZ) (l : Fin k → Paper.Field) : 0 ≤ total Z l :=
  Finset.prod_nonneg fun _ _ => budget_nonneg _ _

lemma budget_id (l : Paper.Field) : budget 1 l = cost l := by
  rw [budget,Finset.sum_eq_single l]
  · simp
  · intro m _ hm
    rw [Matrix.one_apply_ne (Ne.symm hm),norm_zero,zero_mul]
  exact fun hn => (hn (Finset.mem_univ _)).elim

theorem letter_cover (hc : IsCutoff c) (hu : wilsonWeight β c U ≠ 0)
    (x : Lattice N) (m : Paper.Field) : Cover (latticeField x U m) (cost m) := by
  cases m with
  | bilinear u => exact bilinear_cover _ _ _
  | strength i j α =>
    by_cases h : i = j
    · rw [cost,if_pos h,h,lattice_diagonal]
      exact Cover.zero
    rw [cost,if_neg h]
    exact strength_cover hc hu _ _ _ _

lemma mixed_cover (hc : IsCutoff c) (hu : wilsonWeight β c U ≠ 0)
    (Z : MatrixZ) (x : Lattice N) (l : Paper.Field) :
    Cover (Finite.mixed Z x U l) (budget Z l) :=
  Cover.sum fun m => (letter_cover hc hu x m).smul (Z l m)

theorem words_cover (hc : IsCutoff c) (hu : wilsonWeight β c U ≠ 0)
    (Z : MatrixZ) (l : Fin k → Paper.Field) (x : Fin k → Lattice N) :
    Cover (letters Z l x U) (total Z l) :=
  Cover.prod fun i => mixed_cover hc hu Z (x i) (l i)

theorem words_bound (hc : IsCutoff c) (hu : wilsonWeight β c U ≠ 0)
    (Z : MatrixZ) (l : Fin k → Paper.Field) (x : Fin k → Lattice N) :
    ‖reading (opposite N) (fermionLinks U) (letters Z l x U) / massIntegral N‖ ≤ total Z l := by
  obtain ⟨ha,hb⟩ := massless_bound (opposite N) _ ((wilsonFamily N β hc).regular U hu)
  exact (words_cover hc hu Z l x).bound ha hb

end ChargeLimit.Minor
