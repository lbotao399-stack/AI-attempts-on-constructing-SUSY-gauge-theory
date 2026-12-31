import ChargeLimit.ContactShear

/-! The normalized auxiliary average with right-tested orientation.
Its recursion determines every coefficient, including all contacts. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Contact
variable {N : ℕ+}
open ChargeLimit.Finite

/-- Normalization and parity correction for the left multiplier in
`Paper.partial_spec`. -/
def average (N : ℕ+) : Grassmann N →ₗ[ℂ] Grassmann N :=
  (partition N)⁻¹ • (Finite.flip N).toLinearMap.comp rawAverage

lemma average_apply (A : Grassmann N) :
    average N A = (partition N)⁻¹ • Finite.flip N (rawAverage A) := rfl

theorem average_one (N : ℕ+) : average N 1 = 1 := by
  rw [average_apply,raw_one,map_smul,map_one,smul_smul]
  change ((partition N)⁻¹ * partition N) • _ = _
  rw [inv_mul_cancel₀ (partition_ne N),one_smul]

theorem test (A B : Grassmann N) :
    partition N * berezin (average N A * B) =
      eval (0 : FieldOp N) (shiftedField N A * physical N B) := by
  rw [average_apply,smul_mul_assoc,map_smul,smul_eq_mul,← mul_assoc,
    mul_inv_cancel₀ (partition_ne N),one_mul,← flip_move,dual_average,flip_twice]

theorem average_gen (p : Component N) (A : Grassmann N) :
    average N (A * gluino p) = average N A * gluino p +
      ∑ r, C N p r • average N (Paper.deriv r A) := by
  apply sub_eq_zero.mp
  apply berezin_nondegenerate
  intro B
  apply mul_left_cancel₀ (partition_ne N)
  change partition N * berezin ((_ - _) * B) = _
  rw [sub_mul,map_sub,mul_sub,test,exterior_test (eval_parts _),add_mul,map_add,
    mul_add,mul_assoc (average N A),test,Finset.sum_mul,map_sum,Finset.mul_sum]
  simp only [smul_mul_assoc,map_smul,smul_eq_mul,mul_left_comm (partition N),test]
  rw [sub_self,mul_zero]

theorem average_fiber (cut : Lattice N) (V : GaugeField N) (A : Grassmann N) :
    fiber cut V A = partition N *
      berezin (gaussian (C N * overlap cut V) * average N A) := by
  rw [average_apply,mul_smul_comm,map_smul,smul_eq_mul,← mul_assoc,
    mul_inv_cancel₀ (partition_ne N),one_mul,flip_move,flip_gaussian]
  exact fiber_raw cut V A

theorem average_disjoint (Z : MatrixZ) (U : GaugeField (N*2)) (w : Sites N)
    (hw : (w.map Prod.fst).Nodup) :
    average N (rawWord Z U w) = literal Z U w := by
  rw [average_apply,average_word Z U w hw,map_smul,flip_twice,smul_smul,
    inv_mul_cancel₀ (partition_ne N),one_smul]

end ChargeLimit.Contact
