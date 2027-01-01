import ChargeLimit.FlatCost.Budget

/-! Free factors preserve the two weighted estimates even without any bound on the operator norm of the propagator. -/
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

lemma Budget.scale (h : Budget cut r E a) (z : ℂ) :
    Budget cut r (z • E) (‖z‖*a) := by
  refine ⟨mul_nonneg (norm_nonneg _) h.pos,?_,?_,?_⟩
  · rw [Schatten.scale,mul_left_comm (r:ℝ)]
    exact mul_le_mul_of_nonneg_left h.size (norm_nonneg _)
  · rw [smul_mul_assoc,Schatten.scale,mul_left_comm (r:ℝ)]
    exact mul_le_mul_of_nonneg_left h.relative (norm_nonneg _)
  intro X Y hx hy
  rw [smul_mul_assoc,Matrix.trace_smul,norm_smul,mul_left_comm ((r:ℝ)^2) ‖z‖,mul_assoc ‖z‖]
  exact mul_le_mul_of_nonneg_left (h.test X Y hx hy) (norm_nonneg z)

lemma Budget.real (h : Budget cut r E a) (t : ℝ) :
    Budget cut r (t • E) (|t| * a) := by
  simpa only [Complex.coe_smul,Complex.norm_real,Real.norm_eq_abs] using h.scale (t:ℂ)

lemma Budget.left (h : Budget cut r E a) (k : Free cut X) :
    Budget cut r (X*E) (‖X‖*a) := by
  refine ⟨mul_nonneg (norm_nonneg _) h.pos,?_,?_,?_⟩
  · rw [mul_left_comm (r:ℝ)]
    exact (Schatten.left _ _).trans (mul_le_mul_of_nonneg_left h.size (norm_nonneg _))
  · rw [Matrix.mul_assoc,mul_left_comm (r:ℝ)]
    exact (Schatten.left _ _).trans (mul_le_mul_of_nonneg_left h.relative (norm_nonneg _))
  intro B Y hb hy
  rw [Matrix.mul_assoc,Matrix.trace_mul_comm,Matrix.mul_assoc E,Matrix.mul_assoc (B * green cut)]
  refine (h.test B _ hb (hy.mul k.color)).trans ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_mul_le Y X)
    (norm_nonneg B)) (mul_nonneg (sq_nonneg _) h.pos)).trans_eq (by ring)

end ChargeLimit.FlatCost
