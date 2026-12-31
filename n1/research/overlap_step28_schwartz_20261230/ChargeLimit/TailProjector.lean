import ChargeLimit.TailSeries

/-! The projector remainder is uniformly Lipschitz on the full safe
band. No line segment between two admissible fields is required. -/
noncomputable section
open Paper Matrix Filter YM.CF
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tail
attribute [local instance] YM.CF.opCStarAlgebra

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {A B : Op n}

def remainder (A : Op n) (k : ℕ) := projector A - approxP A k

omit [Nonempty n] in
lemma formula (A : Op n) (k : ℕ) :
    remainder A k = (1/32:ℝ) • (A * rem A k) := by
  rw [remainder,projector,polarity,approxP,← smul_sub,add_sub_add_left_eq_sub,
    ← mul_sub,smul_mul_assoc,smul_smul]
  norm_num [rem]

theorem lipschitz (ha : Safe A) (hb : Safe B) (k : ℕ) :
    ‖remainder A k - remainder B k‖ ≤ 65552 * rate^k * ‖A-B‖ := by
  rw [formula,formula,← smul_sub,scaled (by norm_num)]
  have l := (sub_prod A B (rem A k) (rem B k)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (rem_bound ha k) (norm_nonneg _))
      (mul_le_mul hb.bound (rem_change ha hb k) (norm_nonneg _) (by norm_num)))
  exact (mul_le_mul_of_nonneg_left l (by norm_num : (0:ℝ) ≤ 1/32)).trans
    (le_of_eq (by ring))

end ChargeLimit.Tail
