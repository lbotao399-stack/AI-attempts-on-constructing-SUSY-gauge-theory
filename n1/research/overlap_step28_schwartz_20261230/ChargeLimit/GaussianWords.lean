import ChargeLimit.GaussianEvaluation
import Paper.Bilinear

/-! The partial average as an equality in the entire Grassmann
algebra, checked against arbitrary right factors. The parity flip
comes from the side chosen in `partial_spec`. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Finite
variable {N : ℕ+}

theorem six : Six := Paper.six

theorem eval_parts (B : FieldOp N) : Parts (eval B) :=
  fun Y q => gaussian_parts (B:=B) charge_transpose field_square Y q

theorem eval_physical (B : FieldOp N) (X : Grassmann N) :
    eval B (physical N X) = partition N * berezin (gaussian B * X) :=
  second_integral (-onSpin (N:=N) chargeConj) B X

theorem average_word (Z : MatrixZ) (U : GaugeField (N*2)) (w : Sites N)
    (hw : (w.map Prod.fst).Nodup) :
    rawAverage (rawWord Z U w) = partition N • flip N (literal Z U w) := by
  apply sub_eq_zero.mp
  apply berezin_nondegenerate
  intro Y
  change berezin ((_ - _) * Y) = 0
  rw [sub_mul,map_sub,dual_average,(eval_parts _).collapse six Z U w hw,
    eval_physical,smul_mul_assoc,map_smul,smul_eq_mul]
  have h₀ : gaussian (0 : FieldOp N) = 1 := gaussian_zero N
  rw [h₀,one_mul,flip_move,sub_self]

theorem fiber_word (Z : MatrixZ) (U : GaugeField (N*2)) (w : Sites N)
    (hw : (w.map Prod.fst).Nodup) (cut : Lattice N) (V : GaugeField N) :
    fiber cut V (rawWord Z U w) = partition N *
      berezin (gaussian (onSpin chargeConj * overlap cut V) * literal Z U w) := by
  rw [← eval_shifted,(eval_parts _).word six Z U w hw,eval_physical]

end ChargeLimit.Finite
