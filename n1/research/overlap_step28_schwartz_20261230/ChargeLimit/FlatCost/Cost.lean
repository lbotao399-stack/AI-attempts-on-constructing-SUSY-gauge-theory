import ChargeLimit.FlatCost.Change

/-! Allocate the unused part of an operator norm bound to the perturbation. Taking the larger of the two operator norms is essential for extensive perturbations. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FlatCost

open Matrix
open Propagator (Free Clean green flat)
open Schatten (hs)
open scoped NNReal
variable {N : ℕ+} {cut : Paper.Lattice N} {A B C D E F X Y : FieldOp N}
  {a b c d : ℝ} {r : ℝ≥0}

def cap (A B : FieldOp N) := max ‖A‖ ‖B‖

lemma actual (A B : FieldOp N) : ‖A‖ ≤ cap A B := le_max_left _ _
lemma base (A B : FieldOp N) : ‖B‖ ≤ cap A B := le_max_right _ _
lemma cap_nn (A B : FieldOp N) : 0 ≤ cap A B := (norm_nonneg A).trans (actual _ _)

lemma cap_sub (A B C D : FieldOp N) : cap (A+C) (B+D) ≤ cap A B + cap C D :=
  max_le ((norm_add_le _ _).trans (add_le_add (actual _ _) (actual _ _)))
    ((norm_add_le _ _).trans (add_le_add (base _ _) (base _ _)))

lemma cap_mul (A B C D : FieldOp N) : cap (A*C) (B*D) ≤ cap A B * cap C D :=
  max_le ((norm_mul_le _ _).trans (mul_le_mul (actual _ _) (actual _ _)
    (norm_nonneg _) (cap_nn _ _))) ((norm_mul_le _ _).trans (mul_le_mul
    (base _ _) (base _ _) (norm_nonneg _) (cap_nn _ _)))

lemma cap_scale (A B : FieldOp N) (z : ℂ) : cap (z • A) (z • B) = ‖z‖ * cap A B := by
  rw [cap,cap,norm_smul,norm_smul,mul_max_of_nonneg _ _ (norm_nonneg _)]

structure Cost (cut : Paper.Lattice N) (r : ℝ≥0) (A B : FieldOp N) (a : ℝ) : Prop where
  free : Free cut B
  delta : Budget cut r (A-B) (a - cap A B)

lemma Cost.le (h : Cost cut r A B a) : cap A B ≤ a := sub_nonneg.mp h.delta.pos
lemma Cost.left (h : Cost cut r A B a) : ‖A‖ ≤ a := (actual A B).trans h.le
lemma Cost.right (h : Cost cut r A B a) : ‖B‖ ≤ a := (base A B).trans h.le
lemma Cost.mono (h : Cost cut r A B a) (he : a ≤ b) : Cost cut r A B b :=
  ⟨h.free,h.delta.mono (sub_le_sub_right he _)⟩

end ChargeLimit.FlatCost
