import ChargeLimit.IdealFlat
import ChargeLimit.IdealEntry
import ChargeLimit.IdealRow

/-! Uniform bounds after inserting one color-preserving free factor on each side of the inverse. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Propagator

open Matrix
open Dispersion (Phase Momentum Unitary Anti wave angle phase scalar symbol Joint)
variable {N : ℕ+} {cut : Lattice N} {k l : Lattice N} {z : Phase} {i : Fin 4}

open Dispersion (plane)
variable {u : Component N → ℂ} {A : FieldOp N} {p q : Component N}

variable {B C X Y : FieldOp N}

open Schatten (hs)

lemma weighted_square (E : FieldOp N) (cut : Lattice N) :
    hs (E * green cut)^2 ≤ Schatten.load E * 24^2 := by
  apply Schatten.weighted
  intro q
  exact le_of_sq_le_sq (by rw [Schatten.line_square]; exact (uniform cut q).1) (by norm_num)

lemma probe (cut : Lattice N) (hx : Free cut X) (Y : FieldOp N) (p q : Component N) :
    ‖(X * green cut * Y) p q‖ ≤ 24 * (‖X‖ * ‖Y‖) :=
  Schatten.entry _ p q hx.covariance (uniform cut p).1 (by norm_num)

def colorLoad (A : FieldOp N) :=
  ∑ p, ∑ q, if p.2.2 = q.2.2 then ‖A p q‖ else 0

lemma color_nonneg (A : FieldOp N) : 0 ≤ colorLoad A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> simp

theorem color_trace (A : FieldOp N) (hx : Free cut X) (hy : Clean Y) :
    ‖Matrix.trace (A * (X * green cut * Y))‖ ≤ 24 * colorLoad A * (‖X‖ * ‖Y‖) := by
  have hc := (hx.color.mul (green_clean cut)).mul hy
  rw [Matrix.trace,colorLoad,mul_comm (24:ℝ),mul_assoc _ (24:ℝ),Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [Matrix.diag_apply,Matrix.mul_apply,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [norm_mul]
  split
  · exact mul_le_mul_of_nonneg_left (probe _ hx _ q p) (norm_nonneg _)
  next he => rw [hc q p (Ne.symm he),norm_zero,mul_zero,zero_mul]

lemma trace_pair (A B : FieldOp N) (hx : Free cut X) (Y : FieldOp N) :
    ‖Matrix.trace (A * B * (X * green cut * Y))‖ ≤
      hs A * hs (B * green cut) * (‖X‖ * ‖Y‖) := by
  rw [Matrix.mul_assoc,mul_assoc (hs A)]
  exact (Schatten.trace A (B * (X * green cut * Y))).trans
    (mul_le_mul_of_nonneg_left (Schatten.sandwich B Y hx.covariance) (Schatten.nonneg _))

end ChargeLimit.Propagator
