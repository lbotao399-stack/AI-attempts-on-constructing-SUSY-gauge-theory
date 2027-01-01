import ChargeLimit.FlatDet.Factor

/-! Exact normalization of the determinant by its free value. The lower estimate uses the inverse in the field-dependent numerator only at strictly positive mass. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FlatDet

open Matrix
open Propagator (green flat Clean)
variable {n : Type} [Fintype n] [DecidableEq n] {A B E F U : Matrix n n ℂ}
  {x y t a b m : ℝ} {N : ℕ+} {cut : Paper.Lattice N} {V : GaugeField N}

def diff (cut : Paper.Lattice N) (V : GaugeField N) (m : ℝ) :=
  (overlap cut V - flat cut) * green cut * multiplier cut m

lemma relative (cut : Paper.Lattice N) (V : GaugeField N) (hm : 0 ≤ m) (hl : m ≤ 1) :
    1 + diff cut V m = massive cut V m * (base cut m)⁻¹ := by
  have ht : massive cut V m = base cut m + (1-m) • (overlap cut V-flat cut) := by
    change _ = m • 1 + (1-m) • flat cut + _
    rw [massive,smul_sub]
    abel
  rw [diff,Matrix.mul_assoc,resolve _ hm hl,mul_smul_comm,ht,Matrix.add_mul,
    Matrix.mul_nonsing_inv _ (base_unit _ hm hl),smul_mul_assoc]

lemma bridge (cut : Paper.Lattice N) (V : GaugeField N) (hm : 0 ≤ m) (hl : m ≤ 1) :
    (1 + diff cut V m) * base cut m = massive cut V m := by
  rw [relative _ _ hm hl,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (base_unit _ hm hl),Matrix.mul_one]

theorem reverse (cut : Paper.Lattice N) (hv : Paper.Regular V) (hm : 0 < m) (hl : m ≤ 1) :
    ∃ G : FieldOp N, G * (1 + diff cut V m) = 1 ∧ ‖m • G‖ ≤ 1 := by
  refine ⟨base cut m * (massive cut V m)⁻¹,?_,?_⟩
  · rw [relative _ _ hm.le hl,Matrix.mul_assoc,
      Matrix.nonsing_inv_mul_cancel_left _ _ (massive_unit cut hv hm hl),
      Matrix.mul_nonsing_inv _ (base_unit cut hm.le hl)]
  rw [← mul_smul_comm]
  exact (norm_mul_le _ _).trans ((mul_le_mul (contraction cut trivial_regular hm.le hl)
    (mass_inverse cut hv hm.le hl) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

end ChargeLimit.FlatDet
